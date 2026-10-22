import OriginalReferenceAdjunctionTarget
import DifferentialGeometry.Topology.Attachment.AdjunctionHomeomorph

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 300000
set_option linter.unusedSectionVars false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.ActualReferenceFaceUnionProof
open DifferentialGeometry.Topology

/-! ## Gluing two compact faces by the DG quotient universal property -/

section Glue
variable {L R A X Y : Type*} [TopologicalSpace L] [TopologicalSpace R] [TopologicalSpace X] [TopologicalSpace Y]

/-- The sum of two face maps, onto the literal union of their images. -/
def toUnion (a₂ : L → X) (a₃ : R → X) : L ⊕ R → (range a₂ ∪ range a₃ : Set X) :=
  Sum.elim (fun x => ⟨a₂ x, Or.inl ⟨x, rfl⟩⟩) (fun y => ⟨a₃ y, Or.inr ⟨y, rfl⟩⟩)

theorem isQuotientMap_toUnion [CompactSpace L] [CompactSpace R] [T2Space X] {a₂ : L → X} {a₃ : R → X}
    (h₂ : Continuous a₂) (h₃ : Continuous a₃) : IsQuotientMap (toUnion a₂ a₃) := by
  have hc : Continuous (toUnion a₂ a₃) := (h₂.subtype_mk _).sumElim (h₃.subtype_mk _)
  have hs : Surjective (toUnion a₂ a₃) := by
    rintro ⟨_, ⟨x, rfl⟩ | ⟨y, rfl⟩⟩
    · exact ⟨Sum.inl x, rfl⟩
    · exact ⟨Sum.inr y, rfl⟩
  exact hc.isClosedMap.isQuotientMap hc hs

/-- **Gluing.** Two pairs of injective continuous maps of the SAME compact faces, with the SAME cross fibres over
a seam `A`, have homeomorphic unions. This is DG `adjunctionHomeomorphOfFibers` applied twice, then composed. -/
theorem exists_union_homeomorph [CompactSpace L] [CompactSpace R] [T2Space X] [T2Space Y]
    (l : A → L) (r : A → R) {a₂ : L → X} {a₃ : R → X} {b₂ : L → Y} {b₃ : R → Y}
    (ha₂ : Continuous a₂) (ha₃ : Continuous a₃) (hb₂ : Continuous b₂) (hb₃ : Continuous b₃)
    (ia₂ : Injective a₂) (ia₃ : Injective a₃) (ib₂ : Injective b₂) (ib₃ : Injective b₃)
    (ca : ∀ x y, a₂ x = a₃ y ↔ ∃ z, l z = x ∧ r z = y)
    (cb : ∀ x y, b₂ x = b₃ y ↔ ∃ z, l z = x ∧ r z = y) :
    ∃ Q : (range a₂ ∪ range a₃ : Set X) ≃ₜ (range b₂ ∪ range b₃ : Set Y),
      ∀ s : L ⊕ R, Q (toUnion a₂ a₃ s) = toUnion b₂ b₃ s := by
  let Φa := adjunctionHomeomorphOfFibers l r (toUnion a₂ a₃) (isQuotientMap_toUnion ha₂ ha₃)
    (fun x x' h => ia₂ (congrArg Subtype.val h)) (fun y y' h => ia₃ (congrArg Subtype.val h))
    (fun x y => Subtype.ext_iff.trans (ca x y))
  let Φb := adjunctionHomeomorphOfFibers l r (toUnion b₂ b₃) (isQuotientMap_toUnion hb₂ hb₃)
    (fun x x' h => ib₂ (congrArg Subtype.val h)) (fun y y' h => ib₃ (congrArg Subtype.val h))
    (fun x y => Subtype.ext_iff.trans (cb x y))
  refine ⟨Φa.symm.trans Φb, fun s => ?_⟩
  have h : Φa.symm (toUnion a₂ a₃ s) = adjunctionMk l r s := by
    rw [Homeomorph.symm_apply_eq]; rfl
  show Φb (Φa.symm (toUnion a₂ a₃ s)) = _
  rw [h]; rfl

end Glue


/-! ## The two actual whole faces in the original `W` -/

section Faces
open Poincare4D Poincare4D.ProperCobordism Poincare4D.NativeComparisonTransport Poincare4D.CountableMorseSupplier
open Poincare4D.ProperJointHandles Poincare4D.AllStrataCommonCut Poincare4D.ActualJointRoundingContract
open Poincare4D.HCAllStrataCriticalValueContract Poincare4D.ActualCommonLevelPair
open Poincare4D.FiniteCommonCriticalAttachments Poincare4D.ProperMorseHandleAttachment
open Poincare4D.ActualIndexThreeIncomingMarking Poincare4D.RelativeMarkedTrace Poincare4D.ActualMorseLevelSpheres
open Poincare4D.ActualSmoothMorseNormalProducts (E2)
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P] [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {f₀ : P→ℝ} {f₁ : U→ℝ} {u v : ℝ}
  {N : Set (CappedCylinder (U:Set P))} {F : JointFamily U g f₀ f₁ u v N}

theorem smul_mem_closedBall {κ : ℝ} (hκ : 0 < κ) (w : ClosedCell 2) :
    κ • (w : E2) ∈ Metric.closedBall (0:E2) κ := by
  rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos hκ]
  calc κ * ‖(w : E2)‖ ≤ κ * 1 := mul_le_mul_of_nonneg_left w.2 hκ.le
    _ = κ := mul_one κ

theorem kappa₂_pos {c η : ℝ} (C : CommonCrossing F c η) : 0 < Real.sqrt (3*C.scales.b/4) :=
  Real.sqrt_pos.2 (by have := C.scales.positive; positivity)

theorem kappa₃_pos {c η : ℝ} (C : CommonCrossing F c η) (p : InteriorAt (g:=g) (u:=u) (v:=v) c) :
    0 < handleRadius (F.interior.D p.val) * (C.scales.cut.d (.inl p)).s :=
  mul_pos (beltNormalRadius_pos (F.interior.D p.val)) (C.scales.cut.d (.inl p)).s_pos

/-- The cut-cell copy into the original adjunction is injective (its union realization IS `allCellMap`). -/
theorem cellCopy_injective {c ε : ℝ} (T : CutFamily F c ε) (hg : Continuous g) : Injective T.cellCopy := by
  intro q q' h
  apply T.allCellMap_injective
  exact congrArg (fun z => (T.unionHomeomorph hg z).val) h

/-- **The actual outgoing face**, on the WHOLE closed `Θ₂` disk: `(N, y) ↦ H₂(cell(Θ₂⁻¹(κ₂ N, Kb⁻¹ y)))`. -/
def outFace {c₂ η₂ s : ℝ} (C₂ : CommonCrossing F c₂ η₂)
    (H₂ : C₂.scales.cut.adjunction ≃ₜ ({x | g x ≤ s} : Set (CappedCylinder (U:Set P))))
    (p₂ : InteriorAt (g:=g) (u:=u) (v:=v) c₂)
    (Θ₂ : cutFreeFace F c₂ p₂ ≃ₜ
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (Real.sqrt (3*C₂.scales.b/4)) × CellBoundary (5-2)))
    (Kb : CellBoundary 3 ≃ₜ CellBoundary 3) (p : ClosedCell 2 × CellBoundary 3) : CappedCylinder (U:Set P) :=
  (H₂ (C₂.scales.cut.cellCopy ⟨.inl p₂, (Θ₂.symm (⟨Real.sqrt (3*C₂.scales.b/4) • (p.1 : E2),
    smul_mem_closedBall (kappa₂_pos C₂) p.1⟩, Kb.symm p.2)).val⟩)).val

theorem continuous_outFace {c₂ η₂ s : ℝ} (C₂ : CommonCrossing F c₂ η₂)
    (H₂ : C₂.scales.cut.adjunction ≃ₜ ({x | g x ≤ s} : Set (CappedCylinder (U:Set P))))
    (p₂ : InteriorAt (g:=g) (u:=u) (v:=v) c₂)
    (Θ₂ : cutFreeFace F c₂ p₂ ≃ₜ
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (Real.sqrt (3*C₂.scales.b/4)) × CellBoundary (5-2)))
    (Kb : CellBoundary 3 ≃ₜ CellBoundary 3) : Continuous (outFace C₂ H₂ p₂ Θ₂ Kb) := by
  have h1 : Continuous (fun p : ClosedCell 2 × CellBoundary 3 =>
      ((⟨Real.sqrt (3*C₂.scales.b/4) • (p.1 : E2), smul_mem_closedBall (kappa₂_pos C₂) p.1⟩ :
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (Real.sqrt (3*C₂.scales.b/4))), Kb.symm p.2)) :=
    ((continuous_const.smul (continuous_subtype_val.comp continuous_fst)).subtype_mk _).prodMk
      (Kb.symm.continuous.comp continuous_snd)
  exact continuous_subtype_val.comp (H₂.continuous.comp ((continuous_adjunctionCell _ _).comp
    (continuous_sigmaMk.comp (continuous_subtype_val.comp (Θ₂.symm.continuous.comp h1)))))

theorem outFace_injective {c₂ η₂ s : ℝ} (C₂ : CommonCrossing F c₂ η₂)
    (H₂ : C₂.scales.cut.adjunction ≃ₜ ({x | g x ≤ s} : Set (CappedCylinder (U:Set P))))
    (p₂ : InteriorAt (g:=g) (u:=u) (v:=v) c₂)
    (Θ₂ : cutFreeFace F c₂ p₂ ≃ₜ
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (Real.sqrt (3*C₂.scales.b/4)) × CellBoundary (5-2)))
    (Kb : CellBoundary 3 ≃ₜ CellBoundary 3) (hg : Continuous g) : Injective (outFace C₂ H₂ p₂ Θ₂ Kb) := by
  rintro ⟨n, y⟩ ⟨n', y'⟩ h
  have h1 := cellCopy_injective _ hg (H₂.injective (Subtype.val_injective h))
  have h2 := Θ₂.symm.injective (Subtype.val_injective (sigma_mk_injective h1))
  have hN : Real.sqrt (3*C₂.scales.b/4) • (n : E2) = Real.sqrt (3*C₂.scales.b/4) • (n' : E2) :=
    congrArg (fun q => (q.1 : E2)) h2
  have hy : Kb.symm y = Kb.symm y' := congrArg Prod.snd h2
  exact Prod.ext (Subtype.ext (smul_right_injective E2 (kappa₂_pos C₂).ne' hN)) (Kb.symm.injective hy)

/-- The cell point of the incoming face, with its lower-set membership from `cellMap_lower_iff`. -/
theorem inFace_lower {c₃ η₃ : ℝ} (C₃ : CommonCrossing F c₃ η₃) (p₃ : InteriorAt (g:=g) (u:=u) (v:=v) c₃)
    (q : incomingFace F c₃ p₃) : C₃.scales.cut.allCellMap ⟨.inl p₃, q.val⟩ ∈ C₃.scales.cut.lowerSet :=
  (C₃.scales.cut.cellMap_lower_iff (.inl p₃) q.val).mpr q.property

/-- **The actual incoming face**, on the WHOLE original index-three attaching face:
`(m, w) ↦ Hc₁(H₂(L⁻¹(cell(Θ₃⁻¹((Fh(m, κ₃ w)).1, κ₃ w)))))`. -/
def inFace {c₂ η₂ c₃ η₃ s : ℝ} (C₂ : CommonCrossing F c₂ η₂) (C₃ : CommonCrossing F c₃ η₃)
    (H₂ : C₂.scales.cut.adjunction ≃ₜ ({x | g x ≤ s} : Set (CappedCylinder (U:Set P))))
    (L : C₂.scales.cut.adjunction ≃ₜ C₃.scales.cut.lowerSet) (p₃ : InteriorAt (g:=g) (u:=u) (v:=v) c₃)
    (Θ₃ : incomingFace F c₃ p₃ ≃ₜ (CellBoundary 3 × Metric.closedBall (0 : EuclideanSpace ℝ (Fin (5-3)))
      (handleRadius (F.interior.D p₃.val) * (C₃.scales.cut.d (.inl p₃)).s)))
    (Fh : (CellBoundary 3 × E2) ≃ₜ (CellBoundary 3 × E2)) (Hc₁ : CappedCylinder (U:Set P) ≃ₜ CappedCylinder (U:Set P))
    (p : CellBoundary 3 × ClosedCell 2) : CappedCylinder (U:Set P) :=
  Hc₁ (H₂ (L.symm ⟨C₃.scales.cut.allCellMap ⟨.inl p₃, (Θ₃.symm
    ((Fh (p.1, (handleRadius (F.interior.D p₃.val) * (C₃.scales.cut.d (.inl p₃)).s) • (p.2 : E2))).1,
      ⟨(handleRadius (F.interior.D p₃.val) * (C₃.scales.cut.d (.inl p₃)).s) • (p.2 : E2),
        smul_mem_closedBall (kappa₃_pos C₃ p₃) p.2⟩)).val⟩, inFace_lower C₃ p₃ _⟩)).val

theorem continuous_inFace {c₂ η₂ c₃ η₃ s : ℝ} (C₂ : CommonCrossing F c₂ η₂) (C₃ : CommonCrossing F c₃ η₃)
    (H₂ : C₂.scales.cut.adjunction ≃ₜ ({x | g x ≤ s} : Set (CappedCylinder (U:Set P))))
    (L : C₂.scales.cut.adjunction ≃ₜ C₃.scales.cut.lowerSet) (p₃ : InteriorAt (g:=g) (u:=u) (v:=v) c₃)
    (Θ₃ : incomingFace F c₃ p₃ ≃ₜ (CellBoundary 3 × Metric.closedBall (0 : EuclideanSpace ℝ (Fin (5-3)))
      (handleRadius (F.interior.D p₃.val) * (C₃.scales.cut.d (.inl p₃)).s)))
    (Fh : (CellBoundary 3 × E2) ≃ₜ (CellBoundary 3 × E2)) (Hc₁ : CappedCylinder (U:Set P) ≃ₜ CappedCylinder (U:Set P)) :
    Continuous (inFace C₂ C₃ H₂ L p₃ Θ₃ Fh Hc₁) := by
  have hz : Continuous (fun p : CellBoundary 3 × ClosedCell 2 =>
      (handleRadius (F.interior.D p₃.val) * (C₃.scales.cut.d (.inl p₃)).s) • (p.2 : E2)) :=
    continuous_const.smul (continuous_subtype_val.comp continuous_snd)
  have h1 : Continuous (fun p : CellBoundary 3 × ClosedCell 2 =>
      ((Fh (p.1, (handleRadius (F.interior.D p₃.val) * (C₃.scales.cut.d (.inl p₃)).s) • (p.2 : E2))).1,
        (⟨(handleRadius (F.interior.D p₃.val) * (C₃.scales.cut.d (.inl p₃)).s) • (p.2 : E2),
          smul_mem_closedBall (kappa₃_pos C₃ p₃) p.2⟩ : Metric.closedBall (0 : EuclideanSpace ℝ (Fin (5-3)))
            (handleRadius (F.interior.D p₃.val) * (C₃.scales.cut.d (.inl p₃)).s)))) :=
    (continuous_fst.comp (Fh.continuous.comp (continuous_fst.prodMk hz))).prodMk (hz.subtype_mk _)
  have h2 := C₃.scales.cut.continuous_allCellMap.comp
    (continuous_sigmaMk.comp (continuous_subtype_val.comp (Θ₃.symm.continuous.comp h1)))
  exact Hc₁.continuous.comp (continuous_subtype_val.comp (H₂.continuous.comp (L.symm.continuous.comp
    (h2.subtype_mk _))))

theorem inFace_injective {c₂ η₂ c₃ η₃ s : ℝ} (C₂ : CommonCrossing F c₂ η₂) (C₃ : CommonCrossing F c₃ η₃)
    (H₂ : C₂.scales.cut.adjunction ≃ₜ ({x | g x ≤ s} : Set (CappedCylinder (U:Set P))))
    (L : C₂.scales.cut.adjunction ≃ₜ C₃.scales.cut.lowerSet) (p₃ : InteriorAt (g:=g) (u:=u) (v:=v) c₃)
    (Θ₃ : incomingFace F c₃ p₃ ≃ₜ (CellBoundary 3 × Metric.closedBall (0 : EuclideanSpace ℝ (Fin (5-3)))
      (handleRadius (F.interior.D p₃.val) * (C₃.scales.cut.d (.inl p₃)).s)))
    (Fh : (CellBoundary 3 × E2) ≃ₜ (CellBoundary 3 × E2)) (Hc₁ : CappedCylinder (U:Set P) ≃ₜ CappedCylinder (U:Set P))
    (hFh : ∀ q, (Fh q).2 = q.2) : Injective (inFace C₂ C₃ H₂ L p₃ Θ₃ Fh Hc₁) := by
  rintro ⟨m, w⟩ ⟨m', w'⟩ h
  have h1 := L.symm.injective (H₂.injective (Subtype.val_injective (Hc₁.injective h)))
  have h2 := C₃.scales.cut.allCellMap_injective (Subtype.mk.inj h1)
  have h3 := Θ₃.symm.injective (Subtype.val_injective (sigma_mk_injective h2))
  have hκ := (kappa₃_pos C₃ p₃).ne'
  have hw : (handleRadius (F.interior.D p₃.val) * (C₃.scales.cut.d (.inl p₃)).s) • (w : E2) =
      (handleRadius (F.interior.D p₃.val) * (C₃.scales.cut.d (.inl p₃)).s) • (w' : E2) :=
    congrArg (fun q => (q.2 : E2)) h3
  have hww : w = w' := Subtype.ext (smul_right_injective E2 hκ hw)
  subst hww
  have hm1 := congrArg Prod.fst h3
  have hm : Fh (m, (handleRadius (F.interior.D p₃.val) * (C₃.scales.cut.d (.inl p₃)).s) • (w : E2)) =
      Fh (m', (handleRadius (F.interior.D p₃.val) * (C₃.scales.cut.d (.inl p₃)).s) • (w : E2)) :=
    Prod.ext hm1 (by rw [hFh, hFh])
  exact Prod.ext (congrArg Prod.fst (Fh.injective hm)) rfl

end Faces

end Poincare4D.ActualReferenceFaceUnionProof
