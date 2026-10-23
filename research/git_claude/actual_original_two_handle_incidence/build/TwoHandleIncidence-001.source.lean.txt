import OverlapLeaves

/-!
# CL-ACTUAL-ORIGINAL-TWO-HANDLE-INCIDENCE: generic whole-cell top level and incidence

1. `collarLift_eq_s_iff`: from `τ ≤ ℓ`, the collar lift reaches `s` EXACTLY at `τ = ℓ` (strictly increasing on
   the collar, the identity below it).
2. `cell_top_level_iff`: under ONE actual N1 crossing `C` built from ONE suspension `S`, and its trace
   `H = flow ∘ collarLift` through ONE band `B`, an ORIGINAL cell point reaches `s` EXACTLY on the cut free face.
   - `unionHomeomorph_cell`, both reverse leaves and `normalizedFamily_one` give `g (C.homeo z) = c + b/4 ↔ free`.
   - `flow_lift_value` gives `g (H z) = collarLift (g (C.homeo z))`, using the band placement `lo < c + b/4 − ε` and
     `s < hi`.
3. `phi2_H3_sphere`: an `H2` point lying in `H3` has `τ = 0` (because `‖a‖ + t = 1 + τ` on `H2`), hence lies on the
   outgoing face.
4. `whole_cell_incidence`: for EVERY whole-cell `q` and EVERY incoming `(m, w)`, actual equality iff reference
   equality. It uses the top-level iff, the level of `a₃`, the SAME `a₂` formula, `Dtwo.outgoing_formula`/`outgoing_iff`,
   the inverse sphere law of `Ec₂`, and `Q`.

Nothing here identifies two collar maps on an open overlap.
-/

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

namespace Poincare4D.ActualTwoHandleIncidenceProof
open Poincare4D.ActualReferenceRelativeAdjunction Poincare4D.ActualLowerAdjunctionNext
open Poincare4D.ActualJointGlobalRegularFamily Poincare4D.ControlledAllStrataAttachment
open Poincare4D.NativeJointSuspension
open Poincare4D.ActualTwoHandleOverlapLeavesProof (suspensionEndpointLevelIff_holds cutCellInitialLevelIff_holds)
open Poincare4D.ActualReferenceFaceUnionProof (kappa₂_pos)

/-- The collar lift reaches the top level `s` from `τ ≤ ℓ` EXACTLY at `τ = ℓ`. -/
theorem collarLift_eq_s_iff {ℓ ε s τ : ℝ} (hε : 0 < ε) (hs : ℓ < s) (hτ : τ ≤ ℓ) :
    collarLift ℓ ε s τ = s ↔ τ = ℓ := by
  constructor
  · intro h
    by_contra hne
    have hlt : τ < ℓ := lt_of_le_of_ne hτ hne
    rcases le_or_gt τ (ℓ - ε) with h1 | h1
    · rw [collarLift_of_le h1] at h
      linarith
    · rw [collarLift_of_ge h1.le] at h
      have hk : 0 < (s - ℓ) / ε := div_pos (by linarith) hε
      have hkε : (s - ℓ) / ε * ε = s - ℓ := div_mul_cancel₀ _ hε.ne'
      nlinarith [mul_pos (sub_pos.2 hlt) (show (0:ℝ) < 1 + (s - ℓ) / ε by linarith)]
  · rintro rfl
    exact collarLift_ell hε

/-- **Whole-cell top level.** Under ONE actual N1 crossing `C` built from ONE suspension `S`, and its trace `H` through
ONE band `B`, an ORIGINAL cell point reaches the top level `s` EXACTLY on the cut free face. -/
theorem cell_top_level_iff
    {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P] [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
    {U : Opens P} {g : CappedCylinder (U:Set P) → ℝ} {f₀ : P → ℝ} {f₁ : U → ℝ} {u v : ℝ}
    {N : Set (CappedCylinder (U:Set P))} (A₀ : OriginalMorseData U g f₀ f₁) {F : JointFamily U g f₀ f₁ u v N}
    {c η s : ℝ} (C : CommonCrossing F c η)
    (S : GeneralComparisonSuspension U (normalizedFamily C.scales) (C.scales.b/200))
    (hcomp : ∀ z, (C.homeo z).val = S.endpointHomeomorph
      (controlledAllStrataPastingHomeomorph C.scales (C.scales.cut.unionHomeomorph A₀.smooth.continuous z)).val)
    {lo hi ε : ℝ} {R : RegularBand U g lo hi} (B : SmoothTransportFamily U g A₀.smooth lo hi R)
    (hε : 0 < ε) (hlo : lo < c + C.scales.b/4 - ε) (hℓs : c + C.scales.b/4 < s) (hshi : s < hi)
    (H : C.scales.cut.adjunction ≃ₜ ({x | g x ≤ s} : Set (CappedCylinder (U:Set P))))
    (hH : ∀ z, (H z).val = B.dynamics.flow (C.homeo z).val (g (C.homeo z).val -
      collarLift (c + C.scales.b/4) ε s (g (C.homeo z).val)))
    (p : InteriorAt (g:=g) (u:=u) (v:=v) c) (q : cellSpace F c (.inl p)) :
    g (H (C.scales.cut.cellCopy ⟨.inl p, q⟩)).val = s ↔ q ∈ cutFreeFace F c p := by
  have hunion : C.scales.cut.unionHomeomorph A₀.smooth.continuous (C.scales.cut.cellCopy ⟨.inl p, q⟩) =
      ⟨C.scales.cut.allCellMap ⟨.inl p, q⟩, Or.inr ⟨⟨.inl p, q⟩, rfl⟩⟩ :=
    Subtype.ext (C.scales.cut.unionHomeomorph_cell A₀.smooth.continuous _)
  have hlev : g (C.homeo (C.scales.cut.cellCopy ⟨.inl p, q⟩)).val = c + C.scales.b/4 ↔
      q ∈ cutFreeFace F c p := by
    rw [hcomp, hunion, ← cutCellInitialLevelIff_holds C.scales p q, ← suspensionEndpointLevelIff_holds S,
      normalizedFamily_one, sub_sub, sub_eq_zero]
    exact Iff.rfl
  have hx := (C.homeo (C.scales.cut.cellCopy ⟨.inl p, q⟩)).property
  rw [hH, flow_lift_value B hε hlo hℓs hshi _ hx, collarLift_eq_s_iff hε hℓs hx, hlev]

/-- **Reference fact.** A point of the reference `H2` lying in `H3` is on the outgoing face `‖p.2‖ = 1`. -/
theorem phi2_H3_sphere (p : StandardHandle 2 3)
    (h : (ReferencePair.φ2 p : StandardPair.Pt) ∈ StandardPair.H3) : ‖(p.2 : E3)‖ = 1 := by
  have hx := (ReferencePair.cylBall.symm p.2).property
  have h2 : ‖(1 + ((ReferencePair.cylBall.symm p.2 : ReferencePair.cyl) : ℝ × StandardPair.E2).1) •
        (p.1 : StandardPair.E2)‖ +
      (1 - ‖(p.1 : StandardPair.E2)‖) *
        (1 + ((ReferencePair.cylBall.symm p.2 : ReferencePair.cyl) : ℝ × StandardPair.E2).1) ≤ 1 := h.2.1
  have hτ0 : 0 ≤ ((ReferencePair.cylBall.symm p.2 : ReferencePair.cyl) : ℝ × StandardPair.E2).1 := hx.1
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith)] at h2
  have hring : (1 + ((ReferencePair.cylBall.symm p.2 : ReferencePair.cyl) : ℝ × StandardPair.E2).1) *
        ‖(p.1 : StandardPair.E2)‖ +
      (1 - ‖(p.1 : StandardPair.E2)‖) *
        (1 + ((ReferencePair.cylBall.symm p.2 : ReferencePair.cyl) : ℝ × StandardPair.E2).1) =
      1 + ((ReferencePair.cylBall.symm p.2 : ReferencePair.cyl) : ℝ × StandardPair.E2).1 := by ring
  have hτz : ((ReferencePair.cylBall.symm p.2 : ReferencePair.cyl) : ℝ × StandardPair.E2).1 = 0 := by
    linarith
  exact (ReferencePair.cylBall_symm_boundary p.2).1 ⟨hx, Or.inl hτz⟩

/-- **Whole-cell versus incoming three-face incidence.** For EVERY original whole-cell point `q` and EVERY original
incoming-face parameter `(m, w)`, the actual points agree EXACTLY when their reference values agree. -/
theorem whole_cell_incidence
    {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P] [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
    {U : Opens P} {g : CappedCylinder (U:Set P) → ℝ} {f₀ : P → ℝ} {f₁ : U → ℝ} {u v : ℝ}
    {N : Set (CappedCylinder (U:Set P))} {F : JointFamily U g f₀ f₁ u v N} {c₂ η₂ s : ℝ}
    {C₂ : CommonCrossing F c₂ η₂}
    {H₂ : C₂.scales.cut.adjunction ≃ₜ ({x | g x ≤ s} : Set (CappedCylinder (U:Set P)))}
    {p₂ : InteriorAt (g:=g) (u:=u) (v:=v) c₂} {hk2 : F.interior.k p₂.val = 2}
    {Θ₂ : cutFreeFace F c₂ p₂ ≃ₜ
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (Real.sqrt (3*C₂.scales.b/4)) × CellBoundary (5-2))}
    {Kb K₂ : CellBoundary 3 ≃ₜ CellBoundary 3} {Eb Ec₂ : StandardHandle 2 3 ≃ₜ StandardHandle 2 3}
    {Ec₃ : StandardHandle 3 2 ≃ₜ StandardHandle 3 2} {negative : Bool}
    (D : OriginalTwoHandleLowerData C₂ H₂ p₂ hk2 Θ₂ Kb Eb Ec₂)
    (hTop : ∀ q : cellSpace F c₂ (.inl p₂),
      g (H₂ (C₂.scales.cut.cellCopy ⟨.inl p₂, q⟩)).val = s ↔ q ∈ cutFreeFace F c₂ p₂)
    (hEc₂inv : ∀ (n : ClosedCell 2) (y : CellBoundary 3),
      Ec₂.symm (n, cellBoundaryInclusion 3 y) = (n, cellBoundaryInclusion 3 (K₂.symm y)))
    (a₂ : C(ReferenceOutgoingFace, CappedCylinder (U:Set P)))
    (a₃ : C(ReferenceIncomingFace, CappedCylinder (U:Set P)))
    (Q : (range a₂ ∪ range a₃ : Set (CappedCylinder (U:Set P))) ≃ₜ referenceMarkedFaces)
    (ha₂ : ∀ (Nn : ClosedCell 2) (y : CellBoundary 3),
      ∃ hκ : Real.sqrt (3*C₂.scales.b/4) • (Nn : E2) ∈ Metric.closedBall (0:E2) (Real.sqrt (3*C₂.scales.b/4)),
        a₂ (Nn,y) = (H₂ (C₂.scales.cut.cellCopy ⟨.inl p₂,
          (Θ₂.symm (⟨Real.sqrt (3*C₂.scales.b/4) • (Nn:E2),hκ⟩,Kb.symm y)).val⟩)).val)
    (hQ₂ : ∀ p : ReferenceOutgoingFace,
      (Q ⟨a₂ p,Or.inl ⟨p,rfl⟩⟩).val =
        (ReferencePair.φ2 (Ec₂ (p.1,cellBoundaryInclusion 3 p.2)) : StandardPair.Pt))
    (hQ₃ : ∀ p : ReferenceIncomingFace,
      (Q ⟨a₃ p,Or.inr ⟨p,rfl⟩⟩).val =
        (ReferencePair.φ3 (Ec₃ (cellBoundaryInclusion 3 p.1,signedClosedParameter negative p.2)) : StandardPair.Pt))
    (hlev₃ : ∀ p : ReferenceIncomingFace, g (a₃ p) = s) :
    ∀ (q : cellSpace F c₂ (.inl p₂)) (m : CellBoundary 3) (w : ClosedCell 2),
      (H₂ (C₂.scales.cut.cellCopy ⟨.inl p₂,q⟩)).val = a₃ (m,w) ↔
        (ReferencePair.φ2 (Ec₂ (D.sourceEquiv q)) : StandardPair.Pt) =
          (ReferencePair.φ3 (Ec₃ (cellBoundaryInclusion 3 m,
            signedClosedParameter negative w)) : StandardPair.Pt) := by
  intro q m w
  have hκ := kappa₂_pos C₂
  -- a free-face point is the SAME `a₂` point, with source value `(N, y)`
  have hrep : q ∈ cutFreeFace F c₂ p₂ → ∃ (Nn : ClosedCell 2) (y : CellBoundary 3),
      a₂ (Nn, y) = (H₂ (C₂.scales.cut.cellCopy ⟨.inl p₂, q⟩)).val ∧
        D.sourceEquiv q = (Nn, cellBoundaryInclusion 3 y) := by
    intro hq
    let qf : cutFreeFace F c₂ p₂ := ⟨q, hq⟩
    have hn : ‖(Real.sqrt (3*C₂.scales.b/4))⁻¹ • ((Θ₂ qf).1 : E2)‖ ≤ 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hκ, inv_mul_le_iff₀ hκ, mul_one]
      exact mem_closedBall_zero_iff.1 (Θ₂ qf).1.2
    refine ⟨⟨(Real.sqrt (3*C₂.scales.b/4))⁻¹ • ((Θ₂ qf).1 : E2), hn⟩, Kb (Θ₂ qf).2, ?_, ?_⟩
    · obtain ⟨hκN, he⟩ := ha₂ ⟨(Real.sqrt (3*C₂.scales.b/4))⁻¹ • ((Θ₂ qf).1 : E2), hn⟩ (Kb (Θ₂ qf).2)
      have hw : ((⟨Real.sqrt (3*C₂.scales.b/4) •
            (((⟨(Real.sqrt (3*C₂.scales.b/4))⁻¹ • ((Θ₂ qf).1 : E2), hn⟩ : ClosedCell 2)) : E2), hκN⟩ :
            Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (Real.sqrt (3*C₂.scales.b/4))),
          Kb.symm (Kb (Θ₂ qf).2)) = Θ₂ qf :=
        Prod.ext (Subtype.ext (smul_inv_smul₀ hκ.ne' _)) (Kb.symm_apply_apply _)
      rw [he]
      exact (congrArg (fun w => (H₂ (C₂.scales.cut.cellCopy ⟨.inl p₂, (Θ₂.symm w).val⟩)).val) hw).trans
        (by rw [Θ₂.symm_apply_apply])
    · obtain ⟨h1, h2⟩ := D.outgoing_formula qf
      exact Prod.ext (Subtype.ext h1) h2
  -- the SAME `Q` identifies the two faces exactly
  have hQeq : ∀ (x₂ : ReferenceOutgoingFace) (x₃ : ReferenceIncomingFace),
      a₂ x₂ = a₃ x₃ ↔ (ReferencePair.φ2 (Ec₂ (x₂.1, cellBoundaryInclusion 3 x₂.2)) : StandardPair.Pt) =
        (ReferencePair.φ3 (Ec₃ (cellBoundaryInclusion 3 x₃.1, signedClosedParameter negative x₃.2)) :
          StandardPair.Pt) := by
    intro x₂ x₃
    rw [← hQ₂ x₂, ← hQ₃ x₃]
    constructor
    · intro h
      have he : (⟨a₂ x₂, Or.inl ⟨x₂, rfl⟩⟩ : (range a₂ ∪ range a₃ : Set (CappedCylinder (U:Set P)))) =
          ⟨a₃ x₃, Or.inr ⟨x₃, rfl⟩⟩ := Subtype.ext h
      rw [he]
    · intro h
      exact congrArg Subtype.val (Q.injective (Subtype.ext h))
  constructor
  · intro h
    have hq : q ∈ cutFreeFace F c₂ p₂ := (hTop q).1 (by rw [h]; exact hlev₃ (m, w))
    obtain ⟨Nn, y, ha, hse⟩ := hrep hq
    rw [hse]
    exact (hQeq (Nn, y) (m, w)).1 (ha.trans h)
  · intro h
    have h3 : (ReferencePair.φ2 (Ec₂ (D.sourceEquiv q)) : StandardPair.Pt) ∈ StandardPair.H3 := by
      rw [h]
      exact (ReferencePair.φ3 _).property
    have hn1 := phi2_H3_sphere _ h3
    have hse1 : ‖((D.sourceEquiv q).2 : E3)‖ = 1 := by
      have hpp : Ec₂ (D.sourceEquiv q) = ((Ec₂ (D.sourceEquiv q)).1,
          cellBoundaryInclusion 3 ⟨((Ec₂ (D.sourceEquiv q)).2 : E3), hn1⟩) := Prod.ext rfl (Subtype.ext rfl)
      have hinv := congrArg Ec₂.symm hpp
      rw [Ec₂.symm_apply_apply, hEc₂inv] at hinv
      rw [hinv]
      exact (K₂.symm _).2
    have hq : q ∈ cutFreeFace F c₂ p₂ := (D.outgoing_iff q).2 hse1
    obtain ⟨Nn, y, ha, hse⟩ := hrep hq
    rw [hse] at h
    exact ha.symm.trans ((hQeq (Nn, y) (m, w)).2 h)

end Poincare4D.ActualTwoHandleIncidenceProof
