import CollaredFootprint
import Lean

/-! Strict all-owned FINAL gate for CL-ACTUAL-OPEN-COLLARED-FOOTPRINT (contract integration `39a016bfc`, frozen
spec codex-desk `c845ae260`).

It audits ALL declarations, including private and generated ones, in:
- the owned modules: the byte-identical spec copy `OriginalCollaredFootprintTarget`, the proof modules `CollarCore`,
  `CollarPackage`, `CollarAssembly`, `CollaredFootprint`, and this gate;
- every directly consumed supplier, re-audited here:
  - face union and reference caps;
  - signed belt, handle reparametrization, annular comparison, N4d.3 and N4d.1;
  - the regular collar extension, the cut-level tube and the two-critical composition;
  - the reference pair model and the standard pair model target.

The audit runs at the END of this file. It THROWS on a nonstandard axiom dependency, an owned axiom, or an
unsafe/partial/implementedBy declaration. Axiom collection is transitive.

The expanded original-data consumer `originalCollaredFootprint_consumer` USES the proved frozen target. At EVERY
actual transverse meeting, UNDER the explicit N5 premise (stated, never produced), it gives everything in the frozen
target, and in place of bare `Nonempty` a concrete `LevelFaceNeighborhood` `Nb` with:
- the compactness of the actual closed union in `W`;
- `Nb.equiv⁻¹` on the LITERAL fixed faces `φ2 (N, y)`, `φ3 (m, w)`, read back into the ORIGINAL `W` as
  `a₂ (N, Kc₂⁻¹ y)` and `a₃ (Kc₃⁻¹ m, ±w)`;
- STRICT extension: a point of the open actual domain OUTSIDE the closed union, and a point of the open model domain
  OUTSIDE the fixed faces. The open footprint is therefore not a renamed closed-union map.

It is NOT a relative adjunction, an ambient extension, a product or a cancellation. -/

#print axioms Poincare4D.ActualOpenCollaredFootprint.originalReferenceCollaredFootprintTarget_holds
#print axioms Poincare4D.ActualOpenCollaredFootprint.kappa_package
#print axioms Poincare4D.ActualOpenCollaredFootprint.exists_tubes
#print axioms Poincare4D.ActualOpenCollaredFootprint.exists_levelFaceNeighborhood
#print axioms Poincare4D.ActualOpenCollaredFootprint.TwoTubes.exists_glue

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Topology TopologicalSpace
open scoped Manifold ContDiff
open Poincare4D Poincare4D.ProperCobordism Poincare4D.NativeComparisonTransport Poincare4D.CountableMorseSupplier
open Poincare4D.ProperJointHandles Poincare4D.AllStrataCommonCut Poincare4D.ActualJointRoundingContract
open Poincare4D.HCAllStrataCriticalValueContract Poincare4D.ActualCommonLevelPair Poincare4D.RegularLevelSmoothTransport
open Poincare4D.FiniteCommonCriticalAttachments DifferentialGeometry.Topology Poincare4D.ActualTubeCorrection
open Poincare4D.ProperMorseHandleAttachment Poincare4D.ActualRegularMiddleLevelBoundary
open Poincare4D.ActualIndexThreeIncomingMarking Poincare4D.ActualMeridianLocalNormalForm
open Poincare4D.NormalTubeParallelTransversality Poincare4D.TransverseSphereIntersections
open Poincare4D.ActualSupportedMeridianStraightening
open Poincare4D.ActualMarkedTubeRadiusTransport Poincare4D.ActualRegularCollarIsotopyExtension
open Poincare4D.RelativeMarkedTrace Poincare4D.ActualRelativeMarkedNormalCorrection
open Poincare4D.ActualMarkedAnnularComparison Poincare4D.ActualAttachingHandleReparam
open Poincare4D.ActualMarkedAttachingHandleReparam DifferentialGeometry.Topology.Handle
open Poincare4D.ActualSignedBeltDisk Poincare4D.ActualSignedReferencePairNextSpec
open Poincare4D.ActualSignedReferencePairRaw Poincare4D.ActualSignedReferenceCapProof
open Poincare4D.Geometric23Cancellation
open Poincare4D.ActualMarkedTubeGerm (normalBlock)
open Poincare4D.ActualSmoothMorseNormalProducts (NormalSphereProduct NormalProductModel NormalBall E2 E3
  beltTubeOpen actualIndexTwoBeltTubeDiffeomorph)

attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
open Poincare4D.ActualOpenCollaredFootprint (modelRim gauge scaleBase gauge_scaleBase continuous_scaleBase
  mem_frontier_of_t_zero gauge_le_one_of_faces φ2_rim scaleBase_one originalReferenceCollaredFootprintTarget_holds)
open Poincare4D.ActualRelativeFaceFootprint (LevelFaceNeighborhood referenceIntermediateFrontier)

namespace Poincare4D.ActualOpenCollaredFootprintGate
open Poincare4D.ActualReferenceRelativeAdjunction

/-- A fixed face point, as a point of the model open domain of a neighborhood. -/
def faceIn {Y : Type} [TopologicalSpace Y] {g : Y → ℝ} {s : ℝ} {a₂ : C(ReferenceOutgoingFace, Y)}
    {a₃ : C(ReferenceIncomingFace, Y)} {Q : (Set.range a₂ ∪ Set.range a₃ : Set Y) ≃ₜ referenceMarkedFaces}
    (Nb : LevelFaceNeighborhood g s a₂ a₃ Q) (x : referenceMarkedFaces) : Nb.modelOpen :=
  ⟨⟨x.val, Nb.model_frontier x.property⟩, Nb.model_contains x⟩

set_option maxHeartbeats 1600000 in
/-- The expanded content of ONE produced neighborhood (see the module docstring). -/
theorem neighborhood_extras {Y : Type} [TopologicalSpace Y] [T2Space Y] (g : Y → ℝ) (s : ℝ)
    (a₂ : C(ReferenceOutgoingFace, Y)) (a₃ : C(ReferenceIncomingFace, Y))
    (Q : (Set.range a₂ ∪ Set.range a₃ : Set Y) ≃ₜ referenceMarkedFaces) (Nb : LevelFaceNeighborhood g s a₂ a₃ Q)
    (Kc₂ Kc₃ : CellBoundary 3 ≃ₜ CellBoundary 3) (Ec₂ : StandardHandle 2 3 ≃ₜ StandardHandle 2 3)
    (Ec₃ : StandardHandle 3 2 ≃ₜ StandardHandle 3 2) (negative : Bool) (hwh : wholeHandleCapLaws Kc₂ Kc₃ Ec₂ Ec₃)
    (hQ₂ : ∀ p : ReferenceOutgoingFace,
      (Q ⟨a₂ p, Or.inl ⟨p, rfl⟩⟩).val = (ReferencePair.φ2 (Ec₂ (p.1, cellBoundaryInclusion 3 p.2)) : StandardPair.Pt))
    (hQ₃ : ∀ p : ReferenceIncomingFace,
      (Q ⟨a₃ p, Or.inr ⟨p, rfl⟩⟩).val =
        (ReferencePair.φ3 (Ec₃ (cellBoundaryInclusion 3 p.1, signedClosedParameter negative p.2)) : StandardPair.Pt)) :
    IsCompact (Set.range a₂ ∪ Set.range a₃) ∧
    (∀ (Nn : ClosedCell 2) (y : CellBoundary 3),
      ((Nb.equiv.symm (faceIn Nb ⟨(ReferencePair.φ2 (Nn, cellBoundaryInclusion 3 y) : StandardPair.Pt),
        Or.inl ⟨(Nn, y), rfl⟩⟩)).val).val = a₂ (Nn, Kc₂.symm y)) ∧
    (∀ (m : CellBoundary 3) (w : ClosedCell 2),
      ((Nb.equiv.symm (faceIn Nb ⟨(ReferencePair.φ3 (cellBoundaryInclusion 3 m, w) : StandardPair.Pt),
        Or.inr ⟨(m, w), rfl⟩⟩)).val).val = a₃ (Kc₃.symm m, signedClosedParameter negative w)) ∧
    (∃ x : Nb.actualOpen, x.val.val ∉ Set.range a₂ ∪ Set.range a₃) ∧
    (∃ z : Nb.modelOpen, z.val.val ∉ referenceMarkedFaces) := by
  obtain ⟨_, _, h2s, h3s, _, _, _, _⟩ := hwh
  -- `Nb.equiv` on a union point is `Q`
  have hpt : ∀ u : (Set.range a₂ ∪ Set.range a₃ : Set Y),
      Nb.equiv ⟨⟨u.val, Nb.actual_level u⟩, Nb.actual_contains u⟩ = faceIn Nb (Q u) :=
    fun u => Subtype.ext (Subtype.ext (Nb.whole_union_pointwise u))
  -- a model point STRICTLY outside the fixed faces, inside the open model domain
  have hmodel : ∃ z : Nb.modelOpen, z.val.val ∉ referenceMarkedFaces := by
    let N₀ : ClosedCell 2 := ⟨EuclideanSpace.single 0 1, by simp⟩
    have hN₀ : ‖(N₀ : EuclideanSpace ℝ (Fin 2))‖ = 1 := by simp [N₀]
    let c₁ : ReferencePair.cyl := ⟨(1, 0), zero_le_one, le_rfl, by rw [norm_zero]; exact zero_le_one⟩
    let y₁ : CellBoundary 3 :=
      ⟨(ReferencePair.cylBall c₁ : EuclideanSpace ℝ (Fin 3)),
        (ReferencePair.cylBall_boundary c₁).mp ⟨c₁.property, Or.inr (Or.inl rfl)⟩⟩
    have hy₁ : cellBoundaryInclusion 3 y₁ = ReferencePair.cylBall c₁ := Subtype.ext rfl
    set p₀ : StandardPair.Pt := (ReferencePair.φ2 (N₀, cellBoundaryInclusion 3 y₁) : StandardPair.Pt) with hp₀
    have hrim : p₀ ∈ modelRim := by
      refine φ2_rim hN₀ y₁ ?_
      rw [hy₁, Homeomorph.symm_apply_apply]
      rintro ⟨h, -⟩
      exact one_ne_zero h
    have hface : p₀ ∈ referenceMarkedFaces := Or.inl ⟨(N₀, y₁), rfl⟩
    -- the radial ray through the rim point, inside the literal frontier
    have hγm : ∀ r : ℝ, scaleBase (1 + max r 0) p₀ ∈ referenceIntermediateFrontier := by
      intro r
      refine mem_frontier_of_t_zero hrim.1 ?_
      rw [gauge_scaleBase (by positivity), hrim.2, mul_one]
      linarith [le_max_right r 0]
    let γ : ℝ → referenceIntermediateFrontier := fun r => ⟨scaleBase (1 + max r 0) p₀, hγm r⟩
    have hγc : Continuous γ := by
      have h1 : Continuous fun r : ℝ => ((1 + max r 0 : ℝ), p₀) :=
        (continuous_const.add (continuous_id.max continuous_const)).prodMk continuous_const
      exact (continuous_scaleBase.comp h1).subtype_mk _
    have hγ0 : γ 0 ∈ Nb.modelOpen := by
      have h := (faceIn Nb ⟨p₀, hface⟩).property
      have he : γ 0 = (faceIn Nb ⟨p₀, hface⟩).val := by
        apply Subtype.ext
        show scaleBase (1 + max 0 0) p₀ = p₀
        rw [max_self, add_zero, scaleBase_one]
      rw [he]; exact h
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp (Nb.modelOpen.isOpen.preimage hγc) 0 hγ0
    have hr : δ / 2 ∈ Metric.ball (0:ℝ) δ := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ)]; linarith
    refine ⟨⟨γ (δ / 2), hball hr⟩, fun hF => ?_⟩
    have hg := gauge_le_one_of_faces hF
    have hval : (γ (δ / 2) : StandardPair.Pt) = scaleBase (1 + δ / 2) p₀ := by
      show scaleBase (1 + max (δ / 2) 0) p₀ = _
      rw [max_eq_left (half_pos hδ).le]
    rw [show ((⟨γ (δ / 2), hball hr⟩ : Nb.modelOpen).val.val : StandardPair.Pt) = scaleBase (1 + δ / 2) p₀ from hval,
      gauge_scaleBase (by linarith) p₀, hrim.2, mul_one] at hg
    linarith
  refine ⟨(isCompact_range a₂.continuous).union (isCompact_range a₃.continuous), fun Nn y => ?_, fun m w => ?_,
    ?_, hmodel⟩
  · -- the outgoing literal face, read back
    let u : (Set.range a₂ ∪ Set.range a₃ : Set Y) := ⟨a₂ (Nn, Kc₂.symm y), Or.inl ⟨(Nn, Kc₂.symm y), rfl⟩⟩
    have hQu : Q u = ⟨(ReferencePair.φ2 (Nn, cellBoundaryInclusion 3 y) : StandardPair.Pt), Or.inl ⟨(Nn, y), rfl⟩⟩ := by
      apply Subtype.ext
      rw [hQ₂ (Nn, Kc₂.symm y)]
      show (ReferencePair.φ2 (Ec₂ (Nn, cellBoundaryInclusion 3 (Kc₂.symm y))) : StandardPair.Pt) = _
      rw [(h2s Nn (Kc₂.symm y)).1, Kc₂.apply_symm_apply]
    have h := Homeomorph.symm_apply_eq Nb.equiv |>.mpr ((hpt u).trans (congrArg (faceIn Nb) hQu)).symm
    rw [h]
  · -- the incoming literal face, read back through the measured reflection
    let u : (Set.range a₂ ∪ Set.range a₃ : Set Y) := ⟨a₃ (Kc₃.symm m, signedClosedParameter negative w),
      Or.inr ⟨(Kc₃.symm m, signedClosedParameter negative w), rfl⟩⟩
    have hQu : Q u = ⟨(ReferencePair.φ3 (cellBoundaryInclusion 3 m, w) : StandardPair.Pt), Or.inr ⟨(m, w), rfl⟩⟩ := by
      apply Subtype.ext
      rw [hQ₃ (Kc₃.symm m, signedClosedParameter negative w)]
      show (ReferencePair.φ3 (Ec₃ (cellBoundaryInclusion 3 (Kc₃.symm m),
        signedClosedParameter negative (signedClosedParameter negative w))) : StandardPair.Pt) = _
      rw [(h3s (Kc₃.symm m) _).1, Kc₃.apply_symm_apply,
        Poincare4D.ActualReferenceFaceUnionProof.signedClosedParameter_invol]
    have h := Homeomorph.symm_apply_eq Nb.equiv |>.mpr ((hpt u).trans (congrArg (faceIn Nb) hQu)).symm
    rw [h]
  · -- an actual point of the open domain STRICTLY outside the closed union
    obtain ⟨z, hz⟩ := hmodel
    refine ⟨Nb.equiv.symm z, fun hx => hz ?_⟩
    let u : (Set.range a₂ ∪ Set.range a₃ : Set Y) := ⟨(Nb.equiv.symm z).val.val, hx⟩
    have hx' : (⟨⟨u.val, Nb.actual_level u⟩, Nb.actual_contains u⟩ : Nb.actualOpen) = Nb.equiv.symm z := rfl
    have h := hpt u
    rw [hx', Homeomorph.apply_symm_apply] at h
    rw [h]
    exact (Q u).property

set_option maxHeartbeats 4000000 in
/-- Expanded original-data consumer (see the module docstring). -/
theorem originalCollaredFootprint_consumer :
  ∀ {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P] [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
    {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {f₀ : P→ℝ} {f₁ : U→ℝ} {u v : ℝ}
    {N : Set (CappedCylinder (U:Set P))} (A₀ : OriginalMorseData U g f₀ f₁) (F : JointFamily U g f₀ f₁ u v N)
    (_hends : RegularEndpoints (U:=U) (g:=g) (f₀:=f₀) (f₁:=f₁) (u:=u) (v:=v))
    (c₂ : ℝ) (_hc₂ : c₂ ∈ allCriticalValues F) (c₃ : ℝ) (_hc₃ : c₃ ∈ allCriticalValues F)
    (_G : AdjacentGap U g f₀ f₁ c₂ c₃)
    (p₂ : InteriorAt (g:=g) (u:=u) (v:=v) c₂) (hk2 : F.interior.k p₂.val = 2)
    (_hdome : c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2 < c₃)
    (p₃ : InteriorAt (g:=g) (u:=u) (v:=v) c₃) (hk3 : F.interior.k p₃.val = 3)
    (η₂ : ℝ) (_hη₂ : 0 < η₂) (η₃ : ℝ) (_hη₃ : 0 < η₃),
    ∃ (C₂ : CommonCrossing F c₂ η₂)
      (C₃ : CommonCrossing F c₃ (min η₃ (c₃ - (c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2))))
      (H₂ : C₂.scales.cut.adjunction ≃ₜ ({x | g x ≤ (c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2)} : Set (CappedCylinder (U:Set P))))
      (lo₃ hi₃ : ℝ) (R₃ : RegularBand U g lo₃ hi₃)
      (L : C₂.scales.cut.adjunction ≃ₜ C₃.scales.cut.lowerSet)
      (Θ₂ : cutFreeFace F c₂ p₂ ≃ₜ
        (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (Real.sqrt (3*C₂.scales.b/4)) × CellBoundary (5-2)))
      (Θ₃ : incomingFace F c₃ p₃ ≃ₜ (CellBoundary 3 × Metric.closedBall (0 : EuclideanSpace ℝ (Fin (5-3))) (handleRadius (F.interior.D p₃.val) * (C₃.scales.cut.d (.inl p₃)).s)))
      (hs : (c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2) ∈ Icc lo₃ hi₃),
      letI := bandLevelChartedSpace R₃ A₀.smooth (c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2) hs
      letI : IsManifold (𝓡∂ 4) ∞ (FullLevel U g (c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2)) :=
        ActualRegularMiddleLevelSmooth.actualFullLevel_isManifold U g A₀.smooth _
          (bandInteriorRegular R₃ _ hs) (bandBottomRegular R₃ _ hs) (bandTopRegular R₃ _ hs)
      ∃ (Os : Opens (FullLevel U g (c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2)))
        (Ts : NormalSphereProduct (9/8 * handleRadius (indexThreeChart F p₃ hk3)) ≃ₘ⟮NormalProductModel, 𝓡∂ 4⟯ Os)
        (h0 : ‖(0 : E2)‖ < 9/8 * handleRadius (indexThreeChart F p₃ hk3))
        (h02 : ‖(0 : E2)‖ < handleRadius (indexTwoChart F p₂ hk2)),
        ∀ (y₀ m₀ : CellBoundary 3)
          (h₀ : normalSlice (beltTubeOpen U g (indexTwoChart F p₂ hk2)) (actualIndexTwoBeltTubeDiffeomorph U g A₀.smooth (indexTwoChart F p₂ hk2)
            (bandInteriorRegular R₃ _ hs) (bandBottomRegular R₃ _ hs) (bandTopRegular R₃ _ hs)) ⟨0, h02⟩ y₀ = (Ts (⟨0, h0⟩, m₀)).val),
          MeetTransverseAt (normalSlice (beltTubeOpen U g (indexTwoChart F p₂ hk2)) (actualIndexTwoBeltTubeDiffeomorph U g A₀.smooth (indexTwoChart F p₂ hk2)
            (bandInteriorRegular R₃ _ hs) (bandBottomRegular R₃ _ hs) (bandTopRegular R₃ _ hs)) ⟨0, h02⟩)
            (fun m : CellBoundary 3 => (Ts (⟨0, h0⟩, m)).val) y₀ m₀ h₀ →
          -- N5, the EXPLICIT premise: the global zero-section singleton (Whitney/DET, owned elsewhere)
          (∀ y m : CellBoundary 3, normalSlice (beltTubeOpen U g (indexTwoChart F p₂ hk2)) (actualIndexTwoBeltTubeDiffeomorph U g A₀.smooth (indexTwoChart F p₂ hk2)
            (bandInteriorRegular R₃ _ hs) (bandBottomRegular R₃ _ hs) (bandTopRegular R₃ _ hs)) ⟨0, h02⟩ y =
            (Ts (⟨0, h0⟩, m)).val → y = y₀ ∧ m = m₀) →
          ∃ (ξ : PartialDiffeomorph 𝓘(ℝ,E2) 𝓘(ℝ,E2) (CellBoundary 3) E2 ∞)
            (Γ : PartialDiffeomorph 𝓘(ℝ, E2 × E2) 𝓘(ℝ, E2 × E2) (E2 × E2) (E2 × E2) ∞)
            (R : PartialDiffeomorph 𝓘(ℝ,E2) 𝓘(ℝ,E2)
              (normalDomain (beltTubeOpen U g (indexTwoChart F p₂ hk2))
                (fun m : CellBoundary 3 => (Ts (⟨0, h0⟩, m)).val)
                ((contMDiff_subtype_val (I := 𝓡∂ 4) (U := Os)).comp
                  (Ts.contMDiff.comp (contMDiff_const.prodMk contMDiff_id)))) E2 ∞)
            (e₂ e₃ : ℝ) (Fh : (CellBoundary 3 × E2) ≃ₜ (CellBoundary 3 × E2))
            (negative : Bool) (ell : ℝ) (Kb : CellBoundary 3 ≃ₜ CellBoundary 3)
            (Eb : StandardHandle 2 3 ≃ₜ StandardHandle 2 3)
            (Hc : ℝ → (CappedCylinder (U:Set P) ≃ₘ⟮nativeModel, nativeModel⟯ CappedCylinder (U:Set P)))
            (Kc₂ Kc₃ : CellBoundary 3 ≃ₜ CellBoundary 3)
            (Ec₂ : StandardHandle 2 3 ≃ₜ StandardHandle 2 3) (Ec₃ : StandardHandle 3 2 ≃ₜ StandardHandle 3 2),
            -- the measured sign, and the WHOLE original disk normalization with its handle extension
            signedBeltDiskLaws ξ (normalBlock Γ 0) e₃ negative ell Kb Eb ∧
            -- the whole `R.target` disk, and the fixed-cap maps with BOTH whole source-handle extensions
            Metric.closedBall (0:E2) e₂ ⊆ R.target ∧
            referenceCapLaws _ ξ R ell e₂ Kc₂ Kc₃ ∧ wholeHandleCapLaws Kc₂ Kc₃ Ec₂ Ec₃ ∧
            -- the SAME-`W` isotopy: from the identity, `g` preserved, both ends fixed
            Hc 0 = Diffeomorph.refl nativeModel _ ∞ ∧
            (∀ (t : ℝ) (y : CappedCylinder (U:Set P)), g (Hc t y) = g y) ∧
            (∀ (t : ℝ) (y : CappedCylinder (U:Set P)),
              (y ∈ range (bottom (U:Set P)) ∨ y ∈ range (top (U:Set P))) → Hc t y = y) ∧
            (∃ (a₂ : C(ReferenceOutgoingFace, CappedCylinder (U:Set P)))
                (a₃ : C(ReferenceIncomingFace, CappedCylinder (U:Set P))),
              (∀ (Nn : ClosedCell 2) (y : CellBoundary 3),
                ∃ hκ : Real.sqrt (3*C₂.scales.b/4) • (Nn : E2) ∈ Metric.closedBall (0:E2) (Real.sqrt (3*C₂.scales.b/4)),
                  a₂ (Nn,y) = (H₂ (C₂.scales.cut.cellCopy ⟨.inl p₂,
                    (Θ₂.symm (⟨Real.sqrt (3*C₂.scales.b/4) • (Nn:E2),hκ⟩,Kb.symm y)).val⟩)).val) ∧
              (∀ (m : CellBoundary 3) (w : ClosedCell 2),
                ∃ (hw : (handleRadius (F.interior.D p₃.val) * (C₃.scales.cut.d (.inl p₃)).s) • (w:E2) ∈
                    Metric.closedBall (0:E2) (handleRadius (F.interior.D p₃.val) * (C₃.scales.cut.d (.inl p₃)).s))
                  (h : C₃.scales.cut.allCellMap ⟨.inl p₃,
                    (Θ₃.symm ((Fh (m,(handleRadius (F.interior.D p₃.val) * (C₃.scales.cut.d (.inl p₃)).s) • (w:E2))).1,
                      ⟨(handleRadius (F.interior.D p₃.val) * (C₃.scales.cut.d (.inl p₃)).s) • (w:E2),hw⟩)).val⟩ ∈ C₃.scales.cut.lowerSet),
                  a₃ (m,w) = Hc 1 (H₂ (L.symm ⟨_,h⟩)).val) ∧
              ∃ Q : (Set.range a₂ ∪ Set.range a₃ : Set (CappedCylinder (U:Set P))) ≃ₜ referenceMarkedFaces,
                (∀ p : ReferenceOutgoingFace,
                  (Q ⟨a₂ p,Or.inl ⟨p,rfl⟩⟩).val =
                    (ReferencePair.φ2 (Ec₂ (p.1,cellBoundaryInclusion 3 p.2)) : StandardPair.Pt)) ∧
                (∀ p : ReferenceIncomingFace,
                  (Q ⟨a₃ p,Or.inr ⟨p,rfl⟩⟩).val =
                    (ReferencePair.φ3 (Ec₃ (cellBoundaryInclusion 3 p.1,signedClosedParameter negative p.2)) : StandardPair.Pt)) ∧
                ∃ Nb : Poincare4D.ActualRelativeFaceFootprint.LevelFaceNeighborhood g
                  (c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2) a₂ a₃ Q,
                  IsCompact (Set.range a₂ ∪ Set.range a₃) ∧
                  (∀ (Nn : ClosedCell 2) (y : CellBoundary 3),
                    ((Nb.equiv.symm (faceIn Nb ⟨(ReferencePair.φ2 (Nn, cellBoundaryInclusion 3 y) : StandardPair.Pt),
                      Or.inl ⟨(Nn, y), rfl⟩⟩)).val).val = a₂ (Nn, Kc₂.symm y)) ∧
                  (∀ (m : CellBoundary 3) (w : ClosedCell 2),
                    ((Nb.equiv.symm (faceIn Nb ⟨(ReferencePair.φ3 (cellBoundaryInclusion 3 m, w) : StandardPair.Pt),
                      Or.inr ⟨(m, w), rfl⟩⟩)).val).val = a₃ (Kc₃.symm m, signedClosedParameter negative w)) ∧
                  (∃ x : Nb.actualOpen, x.val.val ∉ Set.range a₂ ∪ Set.range a₃) ∧
                  (∃ z : Nb.modelOpen, z.val.val ∉ referenceMarkedFaces)) ∧
            -- EVERY standard attaching point of the ORIGINAL index-three handle, against EVERY closed ORIGINAL
            -- `Θ₂` point `(κ₂ N, Kb⁻¹ y)`: the original incidence IS the fixed reference-face incidence
            ∀ (m : CellBoundary 3) (w : ClosedCell 2),
              ∃ (hw : (handleRadius (F.interior.D p₃.val) * (C₃.scales.cut.d (.inl p₃)).s) • (w : E2) ∈ Metric.closedBall (0 : E2) (handleRadius (F.interior.D p₃.val) * (C₃.scales.cut.d (.inl p₃)).s))
                (h : C₃.scales.cut.allCellMap ⟨.inl p₃,
                  (Θ₃.symm ((Fh (m, (handleRadius (F.interior.D p₃.val) * (C₃.scales.cut.d (.inl p₃)).s) • (w : E2))).1, ⟨(handleRadius (F.interior.D p₃.val) * (C₃.scales.cut.d (.inl p₃)).s) • (w : E2), hw⟩)).val⟩ ∈ C₃.scales.cut.lowerSet),
                ∀ (Nn : ClosedCell 2) (y : CellBoundary 3),
                  ∃ hκ : Real.sqrt (3*C₂.scales.b/4) • (Nn : E2) ∈ Metric.closedBall (0 : E2) (Real.sqrt (3*C₂.scales.b/4)),
                  ((Hc 1 (H₂ (L.symm ⟨_, h⟩)).val =
                      (H₂ (C₂.scales.cut.cellCopy ⟨.inl p₂,
                        (Θ₂.symm (⟨Real.sqrt (3*C₂.scales.b/4) • (Nn : E2), hκ⟩, Kb.symm y)).val⟩)).val) ↔
                    ((ReferencePair.φ2 (Ec₂ (Nn, cellBoundaryInclusion 3 y)) : StandardPair.Pt) =
                      (ReferencePair.φ3 (Ec₃ (cellBoundaryInclusion 3 m, signedClosedParameter negative w)) :
                        StandardPair.Pt))) := by
  intro P _ _ _ _ U g f₀ f₁ u v N A₀ F hends c₂ hc₂ c₃ hc₃ G p₂ hk2 hdome p₃ hk3 η₂ hη₂ η₃ hη₃
  obtain ⟨C₂, C₃, H₂, lo₃, hi₃, R₃, L, Θ₂, Θ₃, hs, Os, Ts, h0, h02, hmeet⟩ :=
    originalReferenceCollaredFootprintTarget_holds A₀ F hends c₂ hc₂ c₃ hc₃ G p₂ hk2 hdome p₃ hk3 η₂ hη₂ η₃ hη₃
  refine ⟨C₂, C₃, H₂, lo₃, hi₃, R₃, L, Θ₂, Θ₃, hs, Os, Ts, h0, h02, ?_⟩
  intro y₀ m₀ h₀ ht hU
  obtain ⟨ξ, Γ, R, e₂, e₃, Fh, negative, ell, Kb, Eb, Hc, Kc₂, Kc₃, Ec₂, Ec₃, hsb, hRt, hcap, hwh, hH0, hg, hends',
    hfaces, hinc⟩ := hmeet y₀ m₀ h₀ ht hU
  obtain ⟨a₂, a₃, law2, law3, Q, hQ2, hQ3, ⟨Nb⟩⟩ := hfaces
  exact ⟨ξ, Γ, R, e₂, e₃, Fh, negative, ell, Kb, Eb, Hc, Kc₂, Kc₃, Ec₂, Ec₃, hsb, hRt, hcap, hwh, hH0, hg, hends',
    ⟨a₂, a₃, law2, law3, Q, hQ2, hQ3, Nb,
      neighborhood_extras g _ a₂ a₃ Q Nb Kc₂ Kc₃ Ec₂ Ec₃ negative hwh hQ2 hQ3⟩, hinc⟩

end Poincare4D.ActualOpenCollaredFootprintGate

/-! ## The audit, run LAST so it also covers every declaration of this gate -/

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`OriginalCollaredFootprintTarget, `CollarCore, `CollarPackage, `CollarAssembly,
    `CollaredFootprint, `GateCollaredFootprint,
    `FaceUnion, `OriginalReferenceAdjunctionTarget, `ActualReferenceBaseAdjunction,
    `ReferenceCaps, `OriginalReferenceCapsTarget, `OriginalReferenceRawTarget, `ReferenceWholeFace,
    `ReferenceCapConsumer, `SignedBeltDiskTarget, `SignedBeltRawTarget, `SignedBelt,
    `AttachingHandleReparamTarget, `HandleReparamRawTarget, `HandleReparam, `AnnularTarget, `Annular,
    `CorrectionTarget, `Correction, `GermTarget, `Germ,
    `Collar, `CollarTarget, `CutTube, `CutTubeTarget, `Composition, `CompositionTarget,
    `ReferencePairModel, `ReferencePairModelTarget, `StandardPairModelTarget]
  let moduleNames := env.header.moduleNames
  let mut counts : Std.HashMap Name Nat := {}
  let mut count : Nat := 0
  for (n, ci) in env.constants.toList do
    let moduleName := match env.getModuleIdxFor? n with
      | some idx => moduleNames[idx.toNat]!
      | none => `GateCollaredFootprint
    if owned.contains moduleName then
      let axs ← collectAxioms n
      unless axs.all allowed.contains do throwError "Nonstandard dependency set for {n}: {axs}"
      if ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
        throwError "Unsafe/partial/implementedBy: {n}"
      if ci.isAxiom then throwError "Owned axiom declaration: {n}"
      count := count + 1
      counts := counts.insert moduleName (counts.getD moduleName 0 + 1)
      liftIO <| IO.println s!"AUDIT\t{moduleName}\t{n}\t{isPrivateName n}\t{n.isInternalDetail}\t{axs}"
  for moduleName in owned do
    let moduleCount := counts.getD moduleName 0
    if moduleCount == 0 then throwError "No audited declarations in {moduleName}"
    liftIO <| IO.println s!"MODULE\t{moduleName}\t{moduleCount}"
  unless env.contains `Poincare4D.ActualOpenCollaredFootprint.originalReferenceCollaredFootprintTarget_holds do
    throwError "Missing producer"
  liftIO <| IO.println s!"COUNT\t{count}"
  liftIO <| IO.println s!"STD3\t{allowed}"
