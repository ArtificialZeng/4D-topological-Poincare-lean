import OriginalReferenceAdjunctionTarget
import DifferentialGeometry.Topology.Attachment.AdjunctionHomeomorph

/-!
# CL-ACTUAL-REFERENCE-MARKED-FACE-UNION: proof

Proves the frozen `Poincare4D.ActualReferenceRelativeAdjunction.originalReferenceFaceUnionTarget` (spec `06602a056`,
freeze commit `eb8ae1479`).

1. **Gluing** (`exists_union_homeomorph`). Two pairs of continuous injective maps of the SAME compact faces into
   Hausdorff spaces, with the SAME cross fibres over a seam, have homeomorphic unions.
   - The sum of the faces maps onto each union by a closed map, hence a quotient map.
   - DG `adjunctionHomeomorphOfFibers` is applied to both, and the results are composed.
   - No quotient topology is reproved.
2. **The actual faces in the ORIGINAL `W`**, both on the WHOLE closed faces:
   - `outFace (N, y) = H₂(cellCopy(Θ₂⁻¹(κ₂ N, Kb⁻¹ y)))`;
   - `inFace (m, w) = Hc 1 (H₂(L⁻¹(allCellMap(Θ₃⁻¹((Fh(m, κ₃ w)).1, κ₃ w)))))`.

   They are continuous by composition. They are injective by the cut library and the supplier law:
   - `cellCopy` is injective because its union realization IS the injective `allCellMap` (`unionHomeomorph_cell`);
   - `allCellMap_injective`;
   - the `Θ`s, `H₂`, `L`, `Hc 1`, `Kb` are homeomorphisms;
   - `κ₂, κ₃ > 0`;
   - `Fh` preserves the normal coordinate (`handleReparamLaws`).
3. **The fixed reference faces** `refOut (N, y) = φ2 (Ec₂ (N, y))` and `refIn (m, w) = φ3 (Ec₃ (m, ±w))`.
   - Their union IS the independently fixed `referenceMarkedFaces` (`referenceMarkedFaces_eq`, from the boundary laws
     of `Ec₂`/`Ec₃` and the measured reflection being an involution).
4. **Cross fibres** on the seam `(N, w) ↦ (N, ξ⁻¹(ell • ±w))` and `(N, w) ↦ (R⁻¹(e₂ N), w)`:
   - actual side: the ORIGINAL raw incidence;
   - reference side: the proved `signed_whole_reference_incidence`.
5. **Producer** (`originalReferenceFaceUnionTarget_holds`). ONE replay of `signedReferencePairRawTarget_holds`.
   - Its SAME witnesses, measured sign and cap/source maps are kept, and the richer `handleReparamLaws` is read
     from the same branch.
   - N5 stays the explicit upstream premise.

The union homeomorphism is an OUTPUT. No relative adjunction, ambient extension, product or cancellation is a premise
or a claim. The lower, vertical and base footprint squares, remote-cell protection and N5 remain separate leaves.
-/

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
  have hs : Continuous (fun p : ClosedCell 2 × CellBoundary 3 => Real.sqrt (3*C₂.scales.b/4) • (p.1 : E2)) := by
    fun_prop
  have h1 := (hs.subtype_mk (fun p => smul_mem_closedBall (kappa₂_pos C₂) p.1)).prodMk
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
      (handleRadius (F.interior.D p₃.val) * (C₃.scales.cut.d (.inl p₃)).s) • (p.2 : E2)) := by
    fun_prop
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
  have hmm : m = m' := congrArg Prod.fst (Fh.injective hm)
  rw [hmm]

end Faces


/-! ## The two fixed reference faces and the common seam -/

section Reference
open Poincare4D.Geometric23Cancellation Poincare4D.ActualSignedReferencePairNextSpec Poincare4D.ActualSignedBeltDisk
open Poincare4D.ActualReferenceRelativeAdjunction (referenceMarkedFaces)
open Poincare4D.ActualSmoothMorseNormalProducts (E2)
open DifferentialGeometry.Topology.Handle
attribute [local instance] TopologicalSpace.Opens.instChartedSpace

theorem signedParameter_invol (negative : Bool) (w : E2) :
    signedParameter negative (signedParameter negative w) = w := by
  cases negative <;> ext i <;> fin_cases i <;> simp [signedParameter]

theorem signedClosedParameter_invol (negative : Bool) (w : ClosedCell 2) :
    signedClosedParameter negative (signedClosedParameter negative w) = w :=
  Subtype.ext (signedParameter_invol negative (w : E2))

theorem continuous_signedClosedParameter (negative : Bool) : Continuous (signedClosedParameter negative) := by
  have h : Continuous (fun w : ClosedCell 2 => signedParameter negative (w : E2)) :=
    (Poincare4D.ActualSignedBeltDiskProof.signedCLM negative).continuous.comp continuous_subtype_val
  exact h.subtype_mk _

theorem cellBoundaryInclusion_injective : Injective (cellBoundaryInclusion 3) := fun _ _ h =>
  Subtype.ext (congrArg (fun z : ClosedCell 3 => (z : EuclideanSpace ℝ (Fin 3))) h)

/-- The fixed reference outgoing face through the cap-normalized source map `Ec₂`. -/
def refOut (Ec₂ : StandardHandle 2 3 ≃ₜ StandardHandle 2 3) (p : ClosedCell 2 × CellBoundary 3) : StandardPair.Pt :=
  (ReferencePair.φ2 (Ec₂ (p.1, cellBoundaryInclusion 3 p.2)) : StandardPair.Pt)

/-- The fixed reference incoming face through `Ec₃` and the measured reflection. -/
def refIn (Ec₃ : StandardHandle 3 2 ≃ₜ StandardHandle 3 2) (negative : Bool) (p : CellBoundary 3 × ClosedCell 2) :
    StandardPair.Pt :=
  (ReferencePair.φ3 (Ec₃ (cellBoundaryInclusion 3 p.1, signedClosedParameter negative p.2)) : StandardPair.Pt)

theorem continuous_refOut (Ec₂ : StandardHandle 2 3 ≃ₜ StandardHandle 2 3) : Continuous (refOut Ec₂) :=
  continuous_subtype_val.comp (ReferencePair.φ2.continuous.comp (Ec₂.continuous.comp
    (continuous_fst.prodMk ((continuous_cellBoundaryInclusion 3).comp continuous_snd))))

theorem continuous_refIn (Ec₃ : StandardHandle 3 2 ≃ₜ StandardHandle 3 2) (negative : Bool) :
    Continuous (refIn Ec₃ negative) :=
  continuous_subtype_val.comp (ReferencePair.φ3.continuous.comp (Ec₃.continuous.comp
    (((continuous_cellBoundaryInclusion 3).comp continuous_fst).prodMk
      ((continuous_signedClosedParameter negative).comp continuous_snd))))

theorem refOut_injective (Ec₂ : StandardHandle 2 3 ≃ₜ StandardHandle 2 3) : Injective (refOut Ec₂) := by
  rintro ⟨n, y⟩ ⟨n', y'⟩ h
  have h1 := Ec₂.injective (ReferencePair.φ2.injective (Subtype.val_injective h))
  have hn : n = n' := congrArg Prod.fst h1
  have hy : cellBoundaryInclusion 3 y = cellBoundaryInclusion 3 y' := congrArg Prod.snd h1
  rw [hn, cellBoundaryInclusion_injective hy]

theorem refIn_injective (Ec₃ : StandardHandle 3 2 ≃ₜ StandardHandle 3 2) (negative : Bool) :
    Injective (refIn Ec₃ negative) := by
  rintro ⟨m, w⟩ ⟨m', w'⟩ h
  have h1 := Ec₃.injective (ReferencePair.φ3.injective (Subtype.val_injective h))
  have hw : signedClosedParameter negative w = signedClosedParameter negative w' := congrArg Prod.snd h1
  have hw' := congrArg (signedClosedParameter negative) hw
  rw [signedClosedParameter_invol, signedClosedParameter_invol] at hw'
  have hm : cellBoundaryInclusion 3 m = cellBoundaryInclusion 3 m' := congrArg Prod.fst h1
  rw [cellBoundaryInclusion_injective hm, hw']

/-- The fixed reference union IS the union of the two cap-normalized reference faces. -/
theorem referenceMarkedFaces_eq (Kc₂ Kc₃ : CellBoundary 3 ≃ₜ CellBoundary 3)
    (Ec₂ : StandardHandle 2 3 ≃ₜ StandardHandle 2 3) (Ec₃ : StandardHandle 3 2 ≃ₜ StandardHandle 3 2)
    (hwh : wholeHandleCapLaws Kc₂ Kc₃ Ec₂ Ec₃) (negative : Bool) :
    referenceMarkedFaces = range (refOut Ec₂) ∪ range (refIn Ec₃ negative) := by
  obtain ⟨_, _, h2s, h3s, _, _, _, _⟩ := hwh
  ext z
  constructor
  · rintro (⟨⟨n, y⟩, rfl⟩ | ⟨⟨m, w⟩, rfl⟩)
    · refine Or.inl ⟨(n, Kc₂.symm y), ?_⟩
      show (ReferencePair.φ2 (Ec₂ (n, cellBoundaryInclusion 3 (Kc₂.symm y))) : StandardPair.Pt) = _
      rw [(h2s n (Kc₂.symm y)).1, Kc₂.apply_symm_apply]
    · refine Or.inr ⟨(Kc₃.symm m, signedClosedParameter negative w), ?_⟩
      show (ReferencePair.φ3 (Ec₃ (cellBoundaryInclusion 3 (Kc₃.symm m),
        signedClosedParameter negative (signedClosedParameter negative w))) : StandardPair.Pt) = _
      rw [(h3s (Kc₃.symm m) _).1, Kc₃.apply_symm_apply, signedClosedParameter_invol]
  · rintro (⟨⟨n, y⟩, rfl⟩ | ⟨⟨m, w⟩, rfl⟩)
    · refine Or.inl ⟨(n, Kc₂ y), ?_⟩
      show _ = (ReferencePair.φ2 (Ec₂ (n, cellBoundaryInclusion 3 y)) : StandardPair.Pt)
      rw [(h2s n y).1]
    · refine Or.inr ⟨(Kc₃ m, signedClosedParameter negative w), ?_⟩
      show _ = (ReferencePair.φ3 (Ec₃ (cellBoundaryInclusion 3 m, signedClosedParameter negative w)) : StandardPair.Pt)
      rw [(h3s m _).1]

/-- The common seam `(N, w)`, on the outgoing side. -/
def seamOut (ξ : PartialDiffeomorph 𝓘(ℝ,E2) 𝓘(ℝ,E2) (CellBoundary 3) E2 ∞) (ell : ℝ) (negative : Bool)
    (z : ClosedCell 2 × ClosedCell 2) : ClosedCell 2 × CellBoundary 3 :=
  (z.1, ξ.symm (ell • signedParameter negative (z.2 : E2)))

/-- The common seam `(N, w)`, on the incoming side. -/
def seamIn {D : Opens (CellBoundary 3)} (R : PartialDiffeomorph 𝓘(ℝ,E2) 𝓘(ℝ,E2) D E2 ∞) (e₂ : ℝ)
    (z : ClosedCell 2 × ClosedCell 2) : CellBoundary 3 × ClosedCell 2 :=
  ((R.symm (e₂ • (z.1 : E2))).val, z.2)

theorem seam_iff (ξ : PartialDiffeomorph 𝓘(ℝ,E2) 𝓘(ℝ,E2) (CellBoundary 3) E2 ∞) (ell : ℝ) (negative : Bool)
    {D : Opens (CellBoundary 3)} (R : PartialDiffeomorph 𝓘(ℝ,E2) 𝓘(ℝ,E2) D E2 ∞) (e₂ : ℝ)
    (x : ClosedCell 2 × CellBoundary 3) (y : CellBoundary 3 × ClosedCell 2) :
    (x.2 = ξ.symm (ell • signedParameter negative (y.2 : E2)) ∧ y.1 = (R.symm (e₂ • (x.1 : E2))).val) ↔
      ∃ z, seamOut ξ ell negative z = x ∧ seamIn R e₂ z = y := by
  obtain ⟨n, yy⟩ := x
  obtain ⟨m, w⟩ := y
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨(n, w), Prod.ext rfl h1.symm, Prod.ext h2.symm rfl⟩
  · rintro ⟨⟨n', w'⟩, hl, hr⟩
    have hn : n' = n := congrArg Prod.fst hl
    have hw : w' = w := congrArg Prod.snd hr
    subst hn hw
    exact ⟨(congrArg Prod.snd hl).symm, (congrArg Prod.fst hr).symm⟩

/-- The reference cross fibres ARE the seam, from the proved `signed_whole_reference_incidence`. -/
theorem ref_cross (D : Opens (CellBoundary 3)) (ξ : PartialDiffeomorph 𝓘(ℝ,E2) 𝓘(ℝ,E2) (CellBoundary 3) E2 ∞)
    (R : PartialDiffeomorph 𝓘(ℝ,E2) 𝓘(ℝ,E2) D E2 ∞) (ell e₂ : ℝ) (Kc₂ Kc₃ : CellBoundary 3 ≃ₜ CellBoundary 3)
    (Ec₂ : StandardHandle 2 3 ≃ₜ StandardHandle 2 3) (Ec₃ : StandardHandle 3 2 ≃ₜ StandardHandle 3 2)
    (hcap : referenceCapLaws D ξ R ell e₂ Kc₂ Kc₃) (hwh : wholeHandleCapLaws Kc₂ Kc₃ Ec₂ Ec₃) (negative : Bool)
    (x : ClosedCell 2 × CellBoundary 3) (y : CellBoundary 3 × ClosedCell 2) :
    refOut Ec₂ x = refIn Ec₃ negative y ↔ ∃ z, seamOut ξ ell negative z = x ∧ seamIn R e₂ z = y := by
  rw [← seam_iff]
  exact signed_whole_reference_incidence D ξ R ell e₂ Kc₂ Kc₃ Ec₂ Ec₃ hcap hwh negative x.1 y.2 x.2 y.1

end Reference


/-! ## The producer: ONE replay of the reference-cap raw producer -/

section Producer
open Poincare4D Poincare4D.ProperCobordism Poincare4D.NativeComparisonTransport Poincare4D.CountableMorseSupplier
open Poincare4D.ProperJointHandles Poincare4D.AllStrataCommonCut Poincare4D.ActualJointRoundingContract
open Poincare4D.HCAllStrataCriticalValueContract Poincare4D.ActualCommonLevelPair Poincare4D.RegularLevelSmoothTransport
open Poincare4D.FiniteCommonCriticalAttachments Poincare4D.ActualTubeCorrection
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
open Poincare4D.ActualSmoothMorseNormalProducts (E2)
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

set_option maxHeartbeats 4000000 in
/-- **`originalReferenceFaceUnionTarget`, PROVED.** -/
theorem originalReferenceFaceUnionTarget_holds :
    Poincare4D.ActualReferenceRelativeAdjunction.originalReferenceFaceUnionTarget := by
  intro P _ _ _ _ U g f₀ f₁ u v N A₀ F hends c₂ hc₂ c₃ hc₃ G p₂ hk2 hdome p₃ hk3 η₂ hη₂ η₃ hη₃
  -- ONE replay of the accepted reference-cap raw producer, SAME witnesses
  obtain ⟨C₂, C₃, H₂, lo₃, hi₃, R₃, B₃, L, Θ₂, Θ₃, hs, Os, Ts, h0, h02, hσ, _, _, _, _, _, _, _, hmeet⟩ :=
    signedReferencePairRawTarget_holds A₀ F hends c₂ hc₂ c₃ hc₃ G p₂ hk2 hdome p₃ hk3 η₂ hη₂ η₃ hη₃
  refine ⟨C₂, C₃, H₂, lo₃, hi₃, R₃, L, Θ₂, Θ₃, hs, Os, Ts, h0, h02, ?_⟩
  intro y₀ m₀ h₀ ht hU
  obtain ⟨hv₀, R, ξ, a, b, Ψ, Q, c, Γ, a₁, δ, ε, _, _, _, _, hW⟩ := hmeet y₀ m₀ h₀ ht
  obtain ⟨J, P', V, r₁, ρ, η, H, _, _, _, _, hN5⟩ := hW univ isOpen_univ (mem_univ _)
  -- N5 is USED here as the explicit upstream premise; nothing below produces it
  obtain ⟨e₂, e₃, _, _, Rr₂, Φ₂, B₂, K₂, Rr₃, Φ₃, B₃', K₃, A, S, _, _, _, hcol⟩ := hN5 hU
  obtain ⟨α, β, Ocol, Fc, _, _, _, _, _, _, sM, sP, χ, Hc, hcl, hg, hends', _, _, Fh, Eh, hrl, _, hnew, _⟩ := hcol
  obtain ⟨negative, ell, Kb, Eb, hsb, hRt, hcaps, hinc⟩ := hnew
  obtain ⟨Kc₂, Kc₃, Ec₂, Ec₃, hcap, hwh⟩ := hcaps
  obtain ⟨_, _, _, _, _, _, _, _, hH0, _⟩ := hcl
  -- the richer supplier law: `Fh` preserves the normal coordinate (`handleReparamLaws`)
  obtain ⟨hFh, _⟩ := id hrl
  have hgc : Continuous g := A₀.smooth.continuous
  have hκ₂0 := kappa₂_pos C₂
  -- the two ACTUAL whole faces in the original `W`
  let a₂ : C(ClosedCell 2 × CellBoundary 3, CappedCylinder (U:Set P)) :=
    ⟨outFace C₂ H₂ p₂ Θ₂ Kb, continuous_outFace C₂ H₂ p₂ Θ₂ Kb⟩
  let a₃ : C(CellBoundary 3 × ClosedCell 2, CappedCylinder (U:Set P)) :=
    ⟨inFace C₂ C₃ H₂ L p₃ Θ₃ Fh (Hc 1).toHomeomorph, continuous_inFace C₂ C₃ H₂ L p₃ Θ₃ Fh (Hc 1).toHomeomorph⟩
  -- actual cross fibres: the ORIGINAL incidence, on the seam
  have ca : ∀ x y, a₂ x = a₃ y ↔ ∃ z, seamOut ξ ell negative z = x ∧ seamIn R e₂ z = y := by
    rintro ⟨n, yy⟩ ⟨m, w⟩
    rw [← seam_iff]
    obtain ⟨_, _, hI⟩ := hinc m w
    have h := hI (Real.sqrt (3*C₂.scales.b/4) • (n : E2)) yy (smul_mem_closedBall hκ₂0 n)
    rw [smul_smul, div_mul_cancel₀ _ hκ₂0.ne'] at h
    exact eq_comm.trans h
  obtain ⟨Q0, hQ0⟩ := exists_union_homeomorph (seamOut ξ ell negative) (seamIn R e₂) a₂.continuous
    a₃.continuous (continuous_refOut Ec₂) (continuous_refIn Ec₃ negative)
    (outFace_injective C₂ H₂ p₂ Θ₂ Kb hgc) (inFace_injective C₂ C₃ H₂ L p₃ Θ₃ Fh (Hc 1).toHomeomorph hFh)
    (refOut_injective Ec₂) (refIn_injective Ec₃ negative) ca
    (ref_cross _ ξ R ell e₂ Kc₂ Kc₃ Ec₂ Ec₃ hcap hwh negative)
  have hY := referenceMarkedFaces_eq Kc₂ Kc₃ Ec₂ Ec₃ hwh negative
  refine ⟨ξ, Γ, R, e₂, e₃, Fh, negative, ell, Kb, Eb, Hc, Kc₂, Kc₃, Ec₂, Ec₃, hsb, hRt, hcap, hwh, hH0, hg,
    fun t y hy => (hends' t y hy).1,
    ⟨a₂, a₃, fun n y => ⟨smul_mem_closedBall hκ₂0 n, rfl⟩,
      fun m w => ⟨smul_mem_closedBall (kappa₃_pos C₃ p₃) w, inFace_lower C₃ p₃ _, rfl⟩,
      Q0.trans (Homeomorph.setCongr hY.symm), fun p => ?_, fun p => ?_⟩, fun m w => ?_⟩
  · show ((Homeomorph.setCongr hY.symm) (Q0 (toUnion a₂ a₃ (Sum.inl p)))).val = _
    rw [hQ0]
    rfl
  · show ((Homeomorph.setCongr hY.symm) (Q0 (toUnion a₂ a₃ (Sum.inr p)))).val = _
    rw [hQ0]
    rfl
  · obtain ⟨hw, h, hI⟩ := hinc m w
    refine ⟨hw, h, fun Nn y => ⟨smul_mem_closedBall hκ₂0 Nn, ?_⟩⟩
    rw [hI _ y, signed_whole_reference_incidence _ ξ R ell e₂ Kc₂ Kc₃ Ec₂ Ec₃ hcap hwh negative Nn w y m,
      smul_smul, div_mul_cancel₀ _ hκ₂0.ne']

end Producer

end Poincare4D.ActualReferenceFaceUnionProof

#print axioms Poincare4D.ActualReferenceFaceUnionProof.originalReferenceFaceUnionTarget_holds
