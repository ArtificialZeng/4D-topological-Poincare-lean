import IncomingMarkingTarget
import PointwiseCrossing

/-!
# CL-ACTUAL-INDEXTHREE-INCOMING-MARKING: proof of N2

1. **Index transports** along `k = 3`: `recombine hk x y = recombine three_le_five (T₃ x) (T₂ y)`.
2. **The ORIGINAL cut cell** (`cut_cell_point`, `cut_cell_level`). `allCellMap = closedHandle D ∘ interiorParameters d`
   and `original_parameters_boxCap` give the literal chart point
   `D.χ (recombine (√(2δ + (R s)²‖y‖²) • x) ((R s) • y))`, with `δ = b/4`, `R = handleRadius D`.
   `interiorParameters_value` gives its level.
3. **Gluing trace** (`incoming_glue`). For an attaching-face parameter, `cellCopy q = lowerCopy (allCellMap q)`: the
   generating relation of the adjunction quotient.
4. **The parameter homeomorphism** `incomingParameter`: `(x, y) ↦ (T₃ x, κ • T₂ y)` from the ENTIRE incoming face onto
   `S² × closedBall 0 κ`, with inverse `(m, n) ↦ (T₃⁻¹ m, κ⁻¹ • T₂⁻¹ n)`.
5. **N2** `indexThreeIncomingTarget_holds`.
   - ONE suspension `S` (`exists_actual_joint_upper_transport_fixing_deep`).
   - The composite `a = e0 ∘ P ∘ cut`, packaged as `CommonCrossing` with the ends law for THIS `S`.
   - The corner flag, from `pasting_free_face_level` and `endpoint_level`.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 400000
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.ActualIndexThreeIncomingMarking
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Handle DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment DifferentialGeometry.Topology.Morse.ManifoldCellAttachment
open ProperCobordism NativeComparisonTransport CountableMorseSupplier RegularLevelSmoothTransport
open ProperJointHandles AllStrataCommonCut ActualJointRoundingContract HCAllStrataCriticalValueContract
open ControlledAllStrataAttachment ActualJointGlobalRegularFamily NativeJointSuspension
open ProperMorseHandleAttachment ProperMorseHandleCharts ActualRegularMiddleLevelBoundary
open ActualCommonLevelPair ActualTubeCorrection FiniteCommonCriticalAttachments CommonEndCutProducer
open EndRoundingSameCut

section Transport

theorem negTransport3_rfl (x : EuclideanSpace ℝ (Fin 3)) : negTransport3 (rfl : 3 = 3) x = x := by
  ext i
  simp [negTransport3, LinearIsometryEquiv.piLpCongrLeft_apply]

theorem posTransport3_rfl (y : EuclideanSpace ℝ (Fin (5-3))) : posTransport3 (rfl : 3 = 3) y = y := by
  ext i
  simp [posTransport3, LinearIsometryEquiv.piLpCongrLeft_apply]

/-- The index transport of the model point along `k = 3`. -/
theorem recombine_transport3 {k : ℕ} (hk : k ≤ 5) (hk3 : k = 3) (x : EuclideanSpace ℝ (Fin k))
    (y : EuclideanSpace ℝ (Fin (5-k))) :
    recombine hk x y = recombine three_le_five (negTransport3 hk3 x) (posTransport3 hk3 y) := by
  subst hk3
  rw [negTransport3_rfl, posTransport3_rfl]

/-- The chart readout of the incoming face in index-three coordinates. -/
theorem incoming_readout {k : ℕ} {hk : k ≤ 5} (hk3 : k = 3) {κ a : ℝ} (hκ : 0 < κ)
    {X : Type*} (χ : MorseModel 5 → X) (x : EuclideanSpace ℝ (Fin k))
    (y : EuclideanSpace ℝ (Fin (5-k))) :
    χ (recombine hk (Real.sqrt (a + κ^2*‖y‖^2) • x) (κ • y)) =
      χ (recombine three_le_five (Real.sqrt (‖κ • posTransport3 hk3 y‖^2 + a) • negTransport3 hk3 x)
        (κ • posTransport3 hk3 y)) := by
  subst hk3
  rw [negTransport3_rfl, posTransport3_rfl, norm_smul, Real.norm_eq_abs, abs_of_pos hκ, mul_pow, add_comm a]

end Transport

section Cell
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
attribute [local instance] CappedBoundary.cappedChartedSpace TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {f₀ : P→ℝ} {f₁ : U→ℝ} {u v c ε : ℝ}
  {N : Set (CappedCylinder (U:Set P))} {F : JointFamily U g f₀ f₁ u v N}

/-- **The ORIGINAL cut cell, literally**: the actual attaching map at every cell parameter is a SAME-chart point. -/
theorem cut_cell_point (T : CutFamily F c ε) (p : InteriorAt (g:=g) (u:=u) (v:=v) c)
    (q : cellSpace F c (.inl p)) :
    T.allCellMap ⟨.inl p, q⟩ =
      (F.interior.D p.val).χ (recombine (F.interior.hk p.val)
        (Real.sqrt (2*T.δ + ((T.d (.inl p)).R * (T.d (.inl p)).s)^2 *
            ‖(q.2 : EuclideanSpace ℝ (Fin (5-F.interior.k p.val)))‖^2) •
          (q.1 : EuclideanSpace ℝ (Fin (F.interior.k p.val))))
        (((T.d (.inl p)).R * (T.d (.inl p)).s) • (q.2 : EuclideanSpace ℝ (Fin (5-F.interior.k p.val))))) := by
  have hE : (T.d (.inl p)).E = handleHeight (F.interior.D p.val) := T.E_eq (.inl p)
  have hR : (T.d (.inl p)).R = handleRadius (F.interior.D p.val) := T.R_eq (.inl p)
  show (F.interior.D p.val).χ (modelHandleMap (F.interior.hk p.val) (handleHeight (F.interior.D p.val))
    (handleRadius (F.interior.D p.val)) (interiorParameters (T.d (.inl p)) q)) = _
  have h' : modelHandleMap (F.interior.hk p.val) (handleHeight (F.interior.D p.val))
      (handleRadius (F.interior.D p.val)) (interiorParameters (T.d (.inl p)) q) =
      (boxCapMap (F.interior.hk p.val) (T.d (.inl p)).δ ((T.d (.inl p)).R * (T.d (.inl p)).s)
        ((T.d (.inl p)).e * (T.d (.inl p)).s / 2) (q, 0)).1 := by
    rw [← hE, ← hR]
    exact congrArg Prod.fst (original_parameters_boxCap (F.interior.hk p.val) (T.d (.inl p)) (q, 0))
  rw [h']
  simp only [boxCapMap, Set.Icc.coe_zero, mul_zero, add_zero, T.δ_eq, norm_smul, Real.norm_eq_abs, mul_pow,
    sq_abs]

/-- The level of the ORIGINAL cut cell (normal-form half factor). -/
theorem cut_cell_level (T : CutFamily F c ε) (p : InteriorAt (g:=g) (u:=u) (v:=v) c)
    (q : cellSpace F c (.inl p)) :
    g (T.allCellMap ⟨.inl p, q⟩) =
      c - T.δ + (T.δ + ((T.d (.inl p)).R * (T.d (.inl p)).s)^2 *
          ‖(q.2 : EuclideanSpace ℝ (Fin (5-F.interior.k p.val)))‖^2/2) *
        (1 - ‖(q.1 : EuclideanSpace ℝ (Fin (F.interior.k p.val)))‖^2) := by
  have h := interiorParameters_value (F.interior.D p.val) (T.d (.inl p)) (T.E_eq (.inl p)) (T.R_eq (.inl p))
    (by rw [T.e_eq (.inl p)]; exact Set.Icc.coe_one) q
  show g (closedHandle (F.interior.D p.val) (interiorParameters (T.d (.inl p)) q)) = _
  rw [h, p.property, T.δ_eq, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  ring

/-- **The actual gluing trace**: an attaching-face cell copy IS the lower copy of its attaching point. -/
theorem incoming_glue (T : CutFamily F c ε) (p : InteriorAt (g:=g) (u:=u) (v:=v) c)
    (q : cellSpace F c (.inl p)) (hq : onFace F c (.inl p) q) (h : T.allCellMap ⟨.inl p, q⟩ ∈ T.lowerSet) :
    T.cellCopy ⟨.inl p, q⟩ = T.lowerCopy ⟨_, h⟩ :=
  Quot.sound ⟨⟨⟨.inl p, q⟩, hq⟩, Or.inl ⟨rfl, rfl⟩⟩

/-- **The parameter homeomorphism** of the ENTIRE incoming face onto `S² × closedBall 0 κ`. -/
def incomingParameter (F : JointFamily U g f₀ f₁ u v N) (c : ℝ) (p : InteriorAt (g:=g) (u:=u) (v:=v) c)
    (hk3 : F.interior.k p.val = 3) {κ : ℝ} (hκ : 0 < κ) :
    incomingFace F c p ≃ₜ (CellBoundary 3 × Metric.closedBall (0 : EuclideanSpace ℝ (Fin (5-3))) κ) where
  toFun q := (⟨negTransport3 hk3 (q.val.1 : EuclideanSpace ℝ (Fin (F.interior.k p.val))), by
      rw [LinearIsometryEquiv.norm_map]; exact q.property⟩,
    ⟨κ • posTransport3 hk3 (q.val.2 : EuclideanSpace ℝ (Fin (5-F.interior.k p.val))), by
      rw [mem_closedBall_zero_iff, norm_smul, LinearIsometryEquiv.norm_map, Real.norm_eq_abs, abs_of_pos hκ]
      exact mul_le_of_le_one_right hκ.le q.val.2.property⟩)
  invFun w := ⟨(⟨(negTransport3 hk3).symm (w.1 : EuclideanSpace ℝ (Fin 3)), by
      rw [LinearIsometryEquiv.norm_map, w.1.property]⟩,
    ⟨κ⁻¹ • (posTransport3 hk3).symm (w.2 : EuclideanSpace ℝ (Fin (5-3))), by
      rw [norm_smul, LinearIsometryEquiv.norm_map, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hκ),
        inv_mul_le_iff₀ hκ, mul_one]
      exact mem_closedBall_zero_iff.1 w.2.property⟩),
    show ‖(negTransport3 hk3).symm (w.1 : EuclideanSpace ℝ (Fin 3))‖ = 1 by
      rw [LinearIsometryEquiv.norm_map, w.1.property]⟩
  left_inv q := by
    apply Subtype.ext
    apply Prod.ext <;> apply Subtype.ext
    · show (negTransport3 hk3).symm (negTransport3 hk3 _) = _
      rw [LinearIsometryEquiv.symm_apply_apply]
    · show κ⁻¹ • (posTransport3 hk3).symm (κ • posTransport3 hk3 _) = _
      rw [map_smul, LinearIsometryEquiv.symm_apply_apply, smul_smul, inv_mul_cancel₀ hκ.ne', one_smul]
  right_inv w := by
    apply Prod.ext <;> apply Subtype.ext
    · show negTransport3 hk3 ((negTransport3 hk3).symm _) = _
      rw [LinearIsometryEquiv.apply_symm_apply]
    · show κ • posTransport3 hk3 (κ⁻¹ • (posTransport3 hk3).symm _) = _
      rw [map_smul, LinearIsometryEquiv.apply_symm_apply, smul_smul, mul_inv_cancel₀ hκ.ne', one_smul]
  continuous_toFun := by
    have h1 : Continuous fun q : incomingFace F c p =>
        negTransport3 hk3 (q.val.1 : EuclideanSpace ℝ (Fin (F.interior.k p.val))) :=
      (negTransport3 hk3).continuous.comp (continuous_subtype_val.comp
        ((continuous_fst (X := ClosedCell (F.interior.k p.val)) (Y := ClosedCell (5-F.interior.k p.val))).comp
          continuous_subtype_val))
    have h2 : Continuous fun q : incomingFace F c p =>
        κ • posTransport3 hk3 (q.val.2 : EuclideanSpace ℝ (Fin (5-F.interior.k p.val))) :=
      ((posTransport3 hk3).continuous.comp (continuous_subtype_val.comp
        ((continuous_snd (X := ClosedCell (F.interior.k p.val)) (Y := ClosedCell (5-F.interior.k p.val))).comp
          continuous_subtype_val))).const_smul κ
    exact Continuous.prodMk (Continuous.subtype_mk h1 _) (Continuous.subtype_mk h2 _)
  continuous_invFun := by
    have h1 : Continuous fun w : CellBoundary 3 × Metric.closedBall (0 : EuclideanSpace ℝ (Fin (5-3))) κ =>
        (negTransport3 hk3).symm (w.1 : EuclideanSpace ℝ (Fin 3)) :=
      (negTransport3 hk3).symm.continuous.comp (continuous_subtype_val.comp continuous_fst)
    have h2 : Continuous fun w : CellBoundary 3 × Metric.closedBall (0 : EuclideanSpace ℝ (Fin (5-3))) κ =>
        κ⁻¹ • (posTransport3 hk3).symm (w.2 : EuclideanSpace ℝ (Fin (5-3))) :=
      ((posTransport3 hk3).symm.continuous.comp (continuous_subtype_val.comp continuous_snd)).const_smul κ⁻¹
    exact Continuous.subtype_mk (Continuous.prodMk (Continuous.subtype_mk h1 _) (Continuous.subtype_mk h2 _)) _

end Cell

section Main
open ActualJointDeepTransport CrossingFreeFace RelativeMarkedTrace ActualMorseLevelSpheres
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {f₀ : P→ℝ} {f₁ : U→ℝ} {u v : ℝ}
  {N : Set (CappedCylinder (U:Set P))}

/-- **N2 PROVED.** ONE actual `CommonCrossing C₃` from ONE actual suspension, with the ORIGINAL index-three incoming
face marked pointwise at the lower cut, the gluing trace, the corner flag and the parameter homeomorphism. -/
theorem indexThreeIncomingTarget_holds :
    indexThreeIncomingTarget (U := U) (g := g) (f₀ := f₀) (f₁ := f₁) (u := u) (v := v) (N := N) := by
  intro A₀ F hends c hc c₂ G p hk3 η hη
  have hbot : ∀ x : P, g (bottom (U:Set P) x) = f₀ x := fun x =>
    congrFun (ActualIsolatedCriticalValueGap.original_bottom_restriction_eq A₀) x
  have htop : ∀ x : U, g (top (U:Set P) x) = f₁ x := fun x =>
    congrFun (ActualIsolatedCriticalValueGap.original_top_restriction_eq A₀) x
  -- ONE actual suspension
  obtain ⟨ρ, hρ, hρη, A, S, E, hES, hdeep, hiff, -, -, -⟩ :=
    exists_actual_joint_upper_transport_fixing_deep F hends c hc η hη A₀.smooth A₀.sublevels hbot htop
  subst hES
  let e0 : ({x : CappedCylinder (U : Set P) | normalizedFamily A (x,0) ≤ 0} : Set _) ≃ₜ
      ({x : CappedCylinder (U : Set P) | g x ≤ c+A.b/4} : Set _) :=
    S.endpointHomeomorph.subtype (fun x => (hiff x).symm)
  let e : (A.cut.lowerSet ∪ range A.cut.allCellMap : Set (CappedCylinder (U:Set P))) ≃ₜ
      ({x : CappedCylinder (U:Set P) | g x ≤ c+A.b/4} : Set _) :=
    (controlledAllStrataPastingHomeomorph A).trans e0
  have hefix (x) (hx : g x.val ≤ c - A.b) : (e x).val = x.val := by
    calc (e x).val = S.endpointHomeomorph (controlledAllStrataPastingHomeomorph A x).val := rfl
         _ = S.endpointHomeomorph x.val :=
           congrArg S.endpointHomeomorph (controlledAllStrataPastingHomeomorph_deep_fixed A x hx)
         _ = x.val := (hdeep x.val hx).1
  let a := (A.cut.unionHomeomorph A₀.smooth.continuous).trans e
  have halower (x : A.cut.lowerSet) :
      (a (A.cut.lowerCopy x)).val = (e ⟨x.val, Or.inl x.property⟩).val :=
    congrArg (fun z => (e z).val) (Subtype.ext (A.cut.unionHomeomorph_lower A₀.smooth.continuous x))
  have hacell (q : A.cut.cells) : (a (A.cut.cellCopy q)).val = (e ⟨A.cut.allCellMap q, Or.inr ⟨q, rfl⟩⟩).val :=
    congrArg (fun z => (e z).val) (Subtype.ext (A.cut.unionHomeomorph_cell A₀.smooth.continuous q))
  have halowerfix (x : A.cut.lowerSet) (hx : g x.val ≤ c - A.b) : (a (A.cut.lowerCopy x)).val = x.val := by
    rw [halower]; exact hefix ⟨x.val, Or.inl x.property⟩ hx
  -- the physical ends of THIS crossing
  have he0ends (y : ({x : CappedCylinder (U : Set P) | normalizedFamily A (x,0) ≤ 0} : Set _)) :
      ((e0 y).val ∈ range (bottom (U:Set P)) ↔ y.val ∈ range (bottom (U:Set P))) ∧
        ((e0 y).val ∈ range (top (U:Set P)) ↔ y.val ∈ range (top (U:Set P))) :=
    S.endpointHomeomorph_ends y.val
  have heends (x : (A.cut.lowerSet ∪ range A.cut.allCellMap : Set (CappedCylinder (U:Set P)))) :
      ((e x).val ∈ range (bottom (U:Set P)) ↔ x.val ∈ range (bottom (U:Set P))) ∧
        ((e x).val ∈ range (top (U:Set P)) ↔ x.val ∈ range (top (U:Set P))) :=
    ⟨(he0ends (controlledAllStrataPastingHomeomorph A x)).1.trans
      (controlledAllStrataPastingHomeomorph_ends_iff A x).1,
     (he0ends (controlledAllStrataPastingHomeomorph A x)).2.trans
      (controlledAllStrataPastingHomeomorph_ends_iff A x).2⟩
  have haends (z : A.cut.adjunction) :
      ((a z).val ∈ range (bottom (U:Set P)) ↔
        (∃ x : A.cut.lowerSet, x.val ∈ range (bottom (U:Set P)) ∧ z = A.cut.lowerCopy x) ∨
        (∃ q : A.cut.cells, A.cut.allCellMap q ∈ range (bottom (U:Set P)) ∧ z = A.cut.cellCopy q)) ∧
      ((a z).val ∈ range (top (U:Set P)) ↔
        (∃ x : A.cut.lowerSet, x.val ∈ range (top (U:Set P)) ∧ z = A.cut.lowerCopy x) ∨
        (∃ q : A.cut.cells, A.cut.allCellMap q ∈ range (top (U:Set P)) ∧ z = A.cut.cellCopy q)) :=
    ⟨(heends (A.cut.unionHomeomorph A₀.smooth.continuous z)).1.trans
      (A.cut.unionHomeomorph_trace A₀.smooth.continuous (range (bottom (U:Set P))) z),
     (heends (A.cut.unionHomeomorph A₀.smooth.continuous z)).2.trans
      (A.cut.unionHomeomorph_trace A₀.smooth.continuous (range (top (U:Set P))) z)⟩
  -- the corner flag: the cut free face goes to the UPPER cut
  have hcorner : ∀ q ∈ cutFreeFace F c p, g (a (A.cut.cellCopy ⟨.inl p, q⟩)).val = c + A.b/4 := by
    intro q hq
    rw [hacell]
    have h1 := endpoint_level S _ (pasting_free_face_level A p q hq)
    have h2 := normalizedFamily_one A (S.endpointHomeomorph (controlledAllStrataPastingHomeomorph A
      ⟨A.cut.allCellMap ⟨.inl p, q⟩, Or.inr ⟨⟨.inl p, q⟩, rfl⟩⟩).val)
    show g (S.endpointHomeomorph (controlledAllStrataPastingHomeomorph A
      ⟨A.cut.allCellMap ⟨.inl p, q⟩, Or.inr ⟨⟨.inl p, q⟩, rfl⟩⟩).val) = c + A.b/4
    linarith
  -- the ORIGINAL cut constants and the literal incoming tube
  have hb := A.positive
  have hR : (A.cut.d (.inl p)).R = handleRadius (F.interior.D p.val) := A.cut.R_eq (.inl p)
  have he1 : (A.cut.d (.inl p)).e = 1 := by rw [A.cut.e_eq (.inl p)]; exact Set.Icc.coe_one
  have hδ : (A.cut.d (.inl p)).δ = A.b/4 := (A.cut.δ_eq _).trans A.cut_eq
  set κ := handleRadius (F.interior.D p.val) * (A.cut.d (.inl p)).s with hκdef
  have hκ : 0 < κ := mul_pos (beltNormalRadius_pos _) (A.cut.d (.inl p)).s_pos
  have hpoint : ∀ q : cellSpace F c (.inl p), A.cut.allCellMap ⟨.inl p, q⟩ =
      (F.interior.D p.val).χ (recombine (F.interior.hk p.val)
        (Real.sqrt (A.b/2 + κ^2 * ‖(q.2 : EuclideanSpace ℝ (Fin (5-F.interior.k p.val)))‖^2) •
          (q.1 : EuclideanSpace ℝ (Fin (F.interior.k p.val))))
        (κ • (q.2 : EuclideanSpace ℝ (Fin (5-F.interior.k p.val))))) := by
    intro q
    rw [cut_cell_point A.cut p q, hR, A.cut_eq, show 2*(A.b/4) = A.b/2 by ring]
  have hlevel : ∀ q : cellSpace F c (.inl p), g (A.cut.allCellMap ⟨.inl p, q⟩) =
      c - A.b/4 + (A.b/4 + κ^2 * ‖(q.2 : EuclideanSpace ℝ (Fin (5-F.interior.k p.val)))‖^2/2) *
        (1 - ‖(q.1 : EuclideanSpace ℝ (Fin (F.interior.k p.val)))‖^2) := by
    intro q
    rw [cut_cell_level A.cut p q, hR, A.cut_eq]
  have hface : ∀ q : cellSpace F c (.inl p), q ∈ incomingFace F c p ↔
      A.cut.allCellMap ⟨.inl p, q⟩ ∈ A.cut.lowerSet :=
    fun q => (A.cut.cellMap_lower_iff (.inl p) q).symm
  have hlow : ∀ q ∈ incomingFace F c p, g (A.cut.allCellMap ⟨.inl p, q⟩) = c - A.b/4 := by
    intro q hq
    have hq' : ‖(q.1 : EuclideanSpace ℝ (Fin (F.interior.k p.val)))‖ = 1 := hq
    rw [hlevel q, hq']; ring
  -- the parameter homeomorphism
  let Θ := incomingParameter F c p hk3 hκ
  have hread : ∀ q : incomingFace F c p, A.cut.allCellMap ⟨.inl p, q.val⟩ =
      (F.interior.D p.val).χ (recombine three_le_five
        (Real.sqrt (‖((Θ q).2 : EuclideanSpace ℝ (Fin (5-3)))‖^2 + A.b/2) • ((Θ q).1 : EuclideanSpace ℝ (Fin 3)))
        ((Θ q).2 : EuclideanSpace ℝ (Fin (5-3)))) :=
    fun q => (hpoint q.val).trans (incoming_readout hk3 hκ (fun m => (F.interior.D p.val).χ m) _ _)
  have hPar : IncomingParameter F A p hk3 κ := by
    refine ⟨Θ, fun _ => ⟨rfl, rfl⟩, fun _ => ⟨rfl, rfl⟩, hread, ?_⟩
    intro w h
    have hq := (Θ.symm w).property
    have hl : A.cut.allCellMap ⟨.inl p, (Θ.symm w).val⟩ ∈ A.cut.lowerSet := (hface _).1 hq
    rw [incoming_glue A.cut p _ hq hl]
    congr 1
    apply Subtype.ext
    show _ = A.cut.allCellMap ⟨.inl p, (Θ.symm w).val⟩
    rw [hread (Θ.symm w), Homeomorph.apply_symm_apply]
  -- the SAME crossing, packaged
  let C : CommonCrossing F c η := ⟨ρ, hρ, hρη, A, a, halowerfix, haends⟩
  refine ⟨C, S, fun z => rfl, hdeep, hρη, A.small.trans hρη, A.cut_eq, hδ, hR, he1, hκ,
    fun m => by rw [(A.sameI p).1], hpoint, hlevel, hface, hlow,
    fun q hq h => incoming_glue A.cut p q hq h, fun q _ _ => hacell ⟨.inl p, q⟩,
    fun q _ hy => hcorner q hy, hPar⟩
end Main

end Poincare4D.ActualIndexThreeIncomingMarking

#print axioms Poincare4D.ActualIndexThreeIncomingMarking.cut_cell_point
#print axioms Poincare4D.ActualIndexThreeIncomingMarking.incoming_glue
#print axioms Poincare4D.ActualIndexThreeIncomingMarking.incomingParameter
#print axioms Poincare4D.ActualIndexThreeIncomingMarking.indexThreeIncomingTarget_holds
