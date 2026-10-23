import MovedWholeThreeHandleTarget
import FaceUnion

/-!
# CL-ACTUAL-MOVED-WHOLE-THREE-HANDLE: the WHOLE original index-three handle (source producer)

`originalThreeHandleData_of_laws` produces `OriginalThreeHandleData` from the SAME original data. It mirrors the
whole index-two `sameOriginalTwoHandleLowerTarget_holds` (`d461ec76e`).

1. **Source equivalence on the WHOLE cell.** `sourceEquiv = handleTransport3 ≫ Ehκ⁻¹ ≫ signFlip`:
   - the canonical index transport on both factors of the whole `cellSpace F c₃ (.inl p₃) = StandardHandle k (5-k)`;
   - then the inverse of the SAME whole handle extension `Ehκ`;
   - then the measured reflection of the closed normal disk.
2. **Literal norms.** `Ehκ` keeps the radial core norm (the cone law) and the normal factor; the reflection is an
   isometry. So the centre, the attaching sphere, the core and the belt side are literal.
3. **Every incoming parameter.** The ORIGINAL inverse `Θ₃` law gives `τ (Θ₃⁻¹ ((Fh (m, κ₃ w)).1, κ₃ w)) =
   ((Fh (m, κ₃ w)).1, w)`. This is `Ehκ (m, w)` by the SAME attaching law, so the source point is `(m, ±w)`.
4. **The actual cell.** The literal `q ↦ allCellMap ⟨.inl p₃, q⟩` is injective and continuous on the compact whole
   cell, hence a closed embedding. Its range is homeomorphic to `H3` by `φ3 ∘ Ec₃ ∘ sourceEquiv`.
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


namespace Poincare4D.ActualMovedWholeThreeHandleProof
open Poincare4D.ActualMovedWholeThreeHandleNext
open Poincare4D.ActualReferenceFaceUnionProof (kappa₃_pos signedClosedParameter_invol
  continuous_signedClosedParameter)

/-- The canonical index-three transports on the WHOLE standard handle. -/
def handleTransport3 {k : ℕ} (hk3 : k = 3) : StandardHandle k (5-k) ≃ₜ StandardHandle 3 2 where
  toFun q := (⟨negTransport3 hk3 (q.1 : EuclideanSpace ℝ (Fin k)), by
      rw [LinearIsometryEquiv.norm_map]
      exact q.1.2⟩,
    ⟨posTransport3 hk3 (q.2 : EuclideanSpace ℝ (Fin (5-k))), by
      rw [LinearIsometryEquiv.norm_map]
      exact q.2.2⟩)
  invFun p := (⟨(negTransport3 hk3).symm (p.1 : EuclideanSpace ℝ (Fin 3)), by
      rw [LinearIsometryEquiv.norm_map]
      exact p.1.2⟩,
    ⟨(posTransport3 hk3).symm (p.2 : EuclideanSpace ℝ (Fin (5-3))), by
      rw [LinearIsometryEquiv.norm_map]
      exact p.2.2⟩)
  left_inv q := Prod.ext (Subtype.ext ((negTransport3 hk3).symm_apply_apply _))
    (Subtype.ext ((posTransport3 hk3).symm_apply_apply _))
  right_inv p := Prod.ext (Subtype.ext ((negTransport3 hk3).apply_symm_apply _))
    (Subtype.ext ((posTransport3 hk3).apply_symm_apply _))
  continuous_toFun :=
    (((negTransport3 hk3).continuous.comp (continuous_subtype_val.comp continuous_fst)).subtype_mk _).prodMk
      (((posTransport3 hk3).continuous.comp (continuous_subtype_val.comp continuous_snd)).subtype_mk _)
  continuous_invFun :=
    (((negTransport3 hk3).symm.continuous.comp (continuous_subtype_val.comp continuous_fst)).subtype_mk _).prodMk
      (((posTransport3 hk3).symm.continuous.comp (continuous_subtype_val.comp continuous_snd)).subtype_mk _)

/-- The measured reflection of the closed normal disk, an involution of the whole standard handle. -/
def signFlip (negative : Bool) : StandardHandle 3 2 ≃ₜ StandardHandle 3 2 where
  toFun p := (p.1, signedClosedParameter negative p.2)
  invFun p := (p.1, signedClosedParameter negative p.2)
  left_inv p := Prod.ext rfl (signedClosedParameter_invol negative p.2)
  right_inv p := Prod.ext rfl (signedClosedParameter_invol negative p.2)
  continuous_toFun := continuous_fst.prodMk ((continuous_signedClosedParameter negative).comp continuous_snd)
  continuous_invFun := continuous_fst.prodMk ((continuous_signedClosedParameter negative).comp continuous_snd)

/-- `φ3` sends a point into `slab Base ∪ H2` exactly when it lies on the attaching region. -/
theorem phi3_attach_iff (p : StandardHandle 3 2) :
    (ReferencePair.φ3 p : StandardPair.Pt) ∈ slab StandardPair.Base ∪ StandardPair.H2 ↔ p ∈ attachingRegion 3 2 := by
  constructor
  · intro h
    have hm : (ReferencePair.φ3 p : StandardPair.Pt) ∈
        StandardPair.H3 ∩ (slab StandardPair.Base ∪ StandardPair.H2) := ⟨(ReferencePair.φ3 p).property, h⟩
    rw [← ReferencePair.φ3_attach] at hm
    obtain ⟨p', hp', he⟩ := hm
    have hpp : p' = p := ReferencePair.φ3.injective (Subtype.ext he)
    rw [← hpp]
    exact hp'
  · intro h
    have hm : (ReferencePair.φ3 p : StandardPair.Pt) ∈
        StandardPair.H3 ∩ (slab StandardPair.Base ∪ StandardPair.H2) := by
      rw [← ReferencePair.φ3_attach]
      exact ⟨p, h, rfl⟩
    exact hm.2

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P] [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
  {U : Opens P} {g : CappedCylinder (U:Set P) → ℝ} {f₀ : P → ℝ} {f₁ : U → ℝ} {u v : ℝ}
  {N : Set (CappedCylinder (U:Set P))} {F : JointFamily U g f₀ f₁ u v N}

/-- **The whole original index-three handle**, from the SAME original `Θ₃` inverse law, the SAME `Ehκ` laws and the
SAME `Ec₃` attaching-region law. -/
theorem originalThreeHandleData_of_laws {c₃ η₃ : ℝ} (C₃ : CommonCrossing F c₃ η₃)
    (p₃ : InteriorAt (g:=g) (u:=u) (v:=v) c₃) (hk3 : F.interior.k p₃.val = 3)
    (Θ₃ : incomingFace F c₃ p₃ ≃ₜ (CellBoundary 3 × Metric.closedBall (0 : EuclideanSpace ℝ (Fin (5-3)))
      (handleRadius (F.interior.D p₃.val) * (C₃.scales.cut.d (.inl p₃)).s)))
    (hΘi : ∀ w, ((Θ₃.symm w).val.1 : EuclideanSpace ℝ (Fin (F.interior.k p₃.val))) =
          (negTransport3 hk3).symm (w.1 : EuclideanSpace ℝ (Fin 3)) ∧
        ((Θ₃.symm w).val.2 : EuclideanSpace ℝ (Fin (5-F.interior.k p₃.val))) =
          (handleRadius (F.interior.D p₃.val) * (C₃.scales.cut.d (.inl p₃)).s)⁻¹ •
            (posTransport3 hk3).symm (w.2 : EuclideanSpace ℝ (Fin (5-3))))
    (Fh : (CellBoundary 3 × E2) ≃ₜ (CellBoundary 3 × E2)) (Ehκ : StandardHandle 3 2 ≃ₜ StandardHandle 3 2)
    (hE2 : ∀ q, (Ehκ q).2 = q.2)
    (hEn : ∀ p, ‖((Ehκ p).1 : EuclideanSpace ℝ (Fin 3))‖ = ‖(p.1 : EuclideanSpace ℝ (Fin 3))‖)
    (hEatt : ∀ (m : CellBoundary 3) (w : ClosedCell 2),
      Ehκ (cellBoundaryInclusion 3 m, w) =
        (cellBoundaryInclusion 3 (Fh (m, (handleRadius (F.interior.D p₃.val) * (C₃.scales.cut.d (.inl p₃)).s) •
          (w : E2))).1, w))
    (negative : Bool) (Ec₃ : StandardHandle 3 2 ≃ₜ StandardHandle 3 2)
    (hEc : Ec₃ '' attachingRegion 3 2 = attachingRegion 3 2) :
    Nonempty (OriginalThreeHandleData C₃ p₃ hk3 Θ₃ Fh Ehκ negative Ec₃) := by
  have hκ := kappa₃_pos C₃ p₃
  let τ : cellSpace F c₃ (.inl p₃) ≃ₜ StandardHandle 3 2 := handleTransport3 hk3
  let se : cellSpace F c₃ (.inl p₃) ≃ₜ StandardHandle 3 2 := (τ.trans Ehκ.symm).trans (signFlip negative)
  have hEsn : ∀ p, ‖((Ehκ.symm p).1 : EuclideanSpace ℝ (Fin 3))‖ = ‖(p.1 : EuclideanSpace ℝ (Fin 3))‖ := by
    intro p
    have h := hEn (Ehκ.symm p)
    rw [Ehκ.apply_symm_apply] at h
    exact h.symm
  have hEs2 : ∀ p, (Ehκ.symm p).2 = p.2 := by
    intro p
    have h := hE2 (Ehκ.symm p)
    rw [Ehκ.apply_symm_apply] at h
    exact h.symm
  -- the literal radial core norm and the literal closed normal disk
  have hcore : ∀ q, ‖((se q).1 : EuclideanSpace ℝ (Fin 3))‖ =
      ‖(q.1 : EuclideanSpace ℝ (Fin (F.interior.k p₃.val)))‖ := by
    intro q
    show ‖((Ehκ.symm (τ q)).1 : EuclideanSpace ℝ (Fin 3))‖ = _
    rw [hEsn]
    show ‖negTransport3 hk3 (q.1 : EuclideanSpace ℝ (Fin (F.interior.k p₃.val)))‖ = _
    rw [LinearIsometryEquiv.norm_map]
  have hnormal : ∀ q, ‖((se q).2 : E2)‖ = ‖(q.2 : EuclideanSpace ℝ (Fin (5-F.interior.k p₃.val)))‖ := by
    intro q
    show ‖signedParameter negative ((Ehκ.symm (τ q)).2 : E2)‖ = _
    rw [Poincare4D.ActualSignedBeltDiskProof.norm_signedParameter, hEs2]
    show ‖posTransport3 hk3 (q.2 : EuclideanSpace ℝ (Fin (5-F.interior.k p₃.val)))‖ = _
    rw [LinearIsometryEquiv.norm_map]
  -- the WHOLE incoming face is the attaching region, in the source and in the model
  have hin : ∀ q, onFace F c₃ (.inl p₃) q ↔ se q ∈ attachingRegion 3 2 := by
    intro q
    show ‖(q.1 : EuclideanSpace ℝ (Fin (F.interior.k p₃.val)))‖ = 1 ↔ ‖((se q).1 : EuclideanSpace ℝ (Fin 3))‖ = 1
    rw [hcore]
  have hEcI : ∀ p, Ec₃ p ∈ attachingRegion 3 2 ↔ p ∈ attachingRegion 3 2 := by
    intro p
    constructor
    · intro h
      rw [← hEc] at h
      obtain ⟨p', hp', he⟩ := h
      rw [← Ec₃.injective he]
      exact hp'
    · intro h
      rw [← hEc]
      exact ⟨p, h, rfl⟩
  have hmodel : ∀ q, onFace F c₃ (.inl p₃) q ↔
      (ReferencePair.φ3 (Ec₃ (se q)) : StandardPair.Pt) ∈ slab StandardPair.Base ∪ StandardPair.H2 := by
    intro q
    rw [phi3_attach_iff, hEcI, hin]
  -- the literal original cell of `W`, a closed embedding of the compact whole cell
  let f : cellSpace F c₃ (.inl p₃) → CappedCylinder (U:Set P) := fun q => C₃.scales.cut.allCellMap ⟨.inl p₃, q⟩
  have hfi : Function.Injective f := fun q q' h => sigma_mk_injective (C₃.scales.cut.allCellMap_injective h)
  have hfc : Continuous f := C₃.scales.cut.continuous_allCellMap.comp continuous_sigmaMk
  have hemb := (hfc.isClosedEmbedding hfi).isEmbedding
  let e₁ : cellSpace F c₃ (.inl p₃) ≃ₜ range f := hemb.toHomeomorph
  have he₁ : ∀ q, e₁.symm ⟨f q, ⟨q, rfl⟩⟩ = q := by
    intro q
    have h : e₁ q = ⟨f q, ⟨q, rfl⟩⟩ := Subtype.ext (hemb.toHomeomorph_apply_coe q)
    rw [← h, e₁.symm_apply_apply]
  let A : range f ≃ₜ StandardPair.H3 := e₁.symm.trans (se.trans (Ec₃.trans ReferencePair.φ3))
  have hevery : ∀ q, (A ⟨f q, ⟨q, rfl⟩⟩).val = (ReferencePair.φ3 (Ec₃ (se q)) : StandardPair.Pt) := by
    intro q
    show (ReferencePair.φ3 (Ec₃ (se (e₁.symm ⟨f q, ⟨q, rfl⟩⟩))) : StandardPair.Pt) = _
    rw [he₁]
  refine ⟨⟨se, fun q => ⟨τ q, rfl, rfl, rfl⟩, hcore, hnormal, ?_, hin, hmodel, ?_, A, hevery⟩⟩
  · -- EVERY original T1 face parameter `(m, w)` is read as `(m, ±w)`
    intro m w hw
    obtain ⟨h1, h2⟩ := hΘi ((Fh (m, (handleRadius (F.interior.D p₃.val) * (C₃.scales.cut.d (.inl p₃)).s) •
      (w : E2))).1, ⟨(handleRadius (F.interior.D p₃.val) * (C₃.scales.cut.d (.inl p₃)).s) • (w : E2), hw⟩)
    have hτ : τ (Θ₃.symm ((Fh (m, (handleRadius (F.interior.D p₃.val) * (C₃.scales.cut.d (.inl p₃)).s) •
        (w : E2))).1, ⟨(handleRadius (F.interior.D p₃.val) * (C₃.scales.cut.d (.inl p₃)).s) • (w : E2), hw⟩)).val =
        Ehκ (cellBoundaryInclusion 3 m, w) := by
      rw [hEatt]
      refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
      · show negTransport3 hk3 _ = _
        rw [h1, LinearIsometryEquiv.apply_symm_apply]
        rfl
      · show posTransport3 hk3 _ = _
        rw [h2, map_smul, LinearIsometryEquiv.apply_symm_apply, inv_smul_smul₀ hκ.ne']
    show signFlip negative (Ehκ.symm (τ _)) = _
    rw [hτ, Ehκ.symm_apply_apply]
    rfl
  · -- the image of the WHOLE incoming face is EXACTLY the model attaching region
    ext y
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact ⟨(ReferencePair.φ3 (Ec₃ (se q))).property, (hmodel q).1 hq⟩
    · intro hy
      rw [← ReferencePair.φ3_attach] at hy
      obtain ⟨p, hp, rfl⟩ := hy
      refine ⟨se.symm (Ec₃.symm p), ?_, ?_⟩
      · show onFace F c₃ (.inl p₃) (se.symm (Ec₃.symm p))
        rw [hin, se.apply_symm_apply, ← hEcI, Ec₃.apply_symm_apply]
        exact hp
      · show (ReferencePair.φ3 (Ec₃ (se (se.symm (Ec₃.symm p)))) : StandardPair.Pt) = _
        rw [se.apply_symm_apply, Ec₃.apply_symm_apply]

end Poincare4D.ActualMovedWholeThreeHandleProof
