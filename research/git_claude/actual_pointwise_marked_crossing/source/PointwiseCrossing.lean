import PointwiseCrossingTarget
import FreeFaceLevelIsotopy

/-!
# CL-ACTUAL-POINTWISE-MARKED-CROSSING: proofs of CP1 and CP2

1. **Index transports.** Along `k = 2` the reindexings `T₂ = negTransport`, `T₃ = posTransport` are linear isometries,
   and `recombine hk x y = recombine two_le_five (T₂ x) (T₃ y)` (`recombine_transport`).
2. **The parameter homeomorphism** `freeFaceParameter`: `(x, y) ↦ (κ • T₂ x, T₃ y)` from the FULL cut free face onto
   `closedBall 0 κ × S²`, with inverse `(n, y) ↦ (κ⁻¹ • T₂⁻¹ n, T₃⁻¹ y)`.
3. **Intertwining** (`belt_intertwining`). Through any map `Φ` carrying the SAME-chart radial points onto the belt tube,
   the radial free-face point of parameter `(x, y)` goes to `beltTubeMap D₂ (κ • T₂ x, T₃ y)`.
4. **CP1** `pointwiseParameterTarget_holds`. The actual crossing of `fullTubeCorrectionTarget_holds`, rebuilt from the
   same radial suspension `S` and the same radial band `B`, with `Θ = freeFaceParameter` and the correction.
5. **CP2** `pointwiseMarkedCrossingTarget_holds`. For `η > 0` the SAME construction at scale `min η r(D₂)²`. Its
   composite `a = e0 ∘ P ∘ cut` is packaged as `CommonCrossing` with `ρ ≤ η`. The ends law comes from
   `S.endpointHomeomorph_ends`, the pasting ends law and the cut trace, exactly as in
   `exists_actual_relative_all_cell_attachment`, but for THIS `S`.

The exact constants come from the actual rounding: `ε = r² = b/4`, `κ² = 2ε + r² = 3b/4`, `2ε = b/2`.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 400000
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.ActualPointwiseMarkedCrossing
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment DifferentialGeometry.Topology.Morse.ManifoldCellAttachment
open ProperCobordism NativeComparisonTransport CountableMorseSupplier RegularLevelSmoothTransport
open ProperJointHandles AllStrataCommonCut ActualJointRoundingContract HCAllStrataCriticalValueContract
open ControlledAllStrataAttachment ActualJointGlobalRegularFamily NativeJointSuspension
open ProperMorseHandleAttachment ProperMorseHandleCharts ActualSmoothMorseNormalProducts ActualMorseLevelSpheres
open ActualRegularMiddleLevelBoundary FramedSphereTransport ActualCommonLevelPair RelativeMarkedTrace
open SingleCrossingThickOverlap ActualNativeInteriorPair ActualTubeCorrection FiniteCommonCriticalAttachments
open ActualFreeFaceLevelIsotopy

section Transport

theorem negTransport_rfl (x : EuclideanSpace ℝ (Fin 2)) : negTransport (rfl : 2 = 2) x = x := by
  ext i
  simp [negTransport, LinearIsometryEquiv.piLpCongrLeft_apply]

theorem posTransport_rfl (y : EuclideanSpace ℝ (Fin (5-2))) : posTransport (rfl : 2 = 2) y = y := by
  ext i
  simp [posTransport, LinearIsometryEquiv.piLpCongrLeft_apply]

/-- The index transport of the model point along `k = 2`. -/
theorem recombine_transport {k : ℕ} (hk : k ≤ 5) (hk2 : k = 2) (x : EuclideanSpace ℝ (Fin k))
    (y : EuclideanSpace ℝ (Fin (5-k))) :
    recombine hk x y = recombine two_le_five (negTransport hk2 x) (posTransport hk2 y) := by
  subst hk2
  rw [negTransport_rfl, posTransport_rfl]

end Transport

section Generic
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
attribute [local instance] CappedBoundary.cappedChartedSpace
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {f₀ : P→ℝ} {f₁ : U→ℝ} {u v : ℝ}
  {N : Set (CappedCylinder (U:Set P))}

/-- **CP1, the actual parameter homeomorphism** of the FULL cut free face onto `closedBall 0 κ × S²`. -/
def freeFaceParameter (F : JointFamily U g f₀ f₁ u v N) (c : ℝ) (p : InteriorAt (g:=g) (u:=u) (v:=v) c)
    (hk2 : F.interior.k p.val = 2) {κ : ℝ} (hκ : 0 < κ) :
    cutFreeFace F c p ≃ₜ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) κ × CellBoundary (5-2)) where
  toFun q := (⟨κ • negTransport hk2 (q.val.1 : EuclideanSpace ℝ (Fin (F.interior.k p.val))), by
      rw [mem_closedBall_zero_iff, norm_smul, LinearIsometryEquiv.norm_map, Real.norm_eq_abs, abs_of_pos hκ]
      exact mul_le_of_le_one_right hκ.le q.val.1.property⟩,
    ⟨posTransport hk2 (q.val.2 : EuclideanSpace ℝ (Fin (5-F.interior.k p.val))), by
      rw [LinearIsometryEquiv.norm_map]; exact q.property⟩)
  invFun w := ⟨(⟨κ⁻¹ • (negTransport hk2).symm (w.1 : EuclideanSpace ℝ (Fin 2)), by
      rw [norm_smul, LinearIsometryEquiv.norm_map, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hκ),
        inv_mul_le_iff₀ hκ, mul_one]
      exact mem_closedBall_zero_iff.1 w.1.property⟩,
    ⟨(posTransport hk2).symm (w.2 : EuclideanSpace ℝ (Fin (5-2))), by
      rw [LinearIsometryEquiv.norm_map, w.2.property]⟩),
    show ‖(posTransport hk2).symm (w.2 : EuclideanSpace ℝ (Fin (5-2)))‖ = 1 by
      rw [LinearIsometryEquiv.norm_map, w.2.property]⟩
  left_inv q := by
    apply Subtype.ext
    apply Prod.ext <;> apply Subtype.ext
    · show κ⁻¹ • (negTransport hk2).symm (κ • negTransport hk2 _) = _
      rw [map_smul, LinearIsometryEquiv.symm_apply_apply, smul_smul, inv_mul_cancel₀ hκ.ne', one_smul]
    · show (posTransport hk2).symm (posTransport hk2 _) = _
      rw [LinearIsometryEquiv.symm_apply_apply]
  right_inv w := by
    apply Prod.ext <;> apply Subtype.ext
    · show κ • negTransport hk2 (κ⁻¹ • (negTransport hk2).symm _) = _
      rw [map_smul, LinearIsometryEquiv.apply_symm_apply, smul_smul, mul_inv_cancel₀ hκ.ne', one_smul]
    · show posTransport hk2 ((posTransport hk2).symm _) = _
      rw [LinearIsometryEquiv.apply_symm_apply]
  continuous_toFun := by
    have h1 : Continuous fun q : cutFreeFace F c p =>
        κ • negTransport hk2 (q.val.1 : EuclideanSpace ℝ (Fin (F.interior.k p.val))) :=
      ((negTransport hk2).continuous.comp (continuous_subtype_val.comp
        ((continuous_fst (X := ClosedCell (F.interior.k p.val)) (Y := ClosedCell (5-F.interior.k p.val))).comp
          continuous_subtype_val))).const_smul κ
    have h2 : Continuous fun q : cutFreeFace F c p =>
        posTransport hk2 (q.val.2 : EuclideanSpace ℝ (Fin (5-F.interior.k p.val))) :=
      (posTransport hk2).continuous.comp (continuous_subtype_val.comp
        ((continuous_snd (X := ClosedCell (F.interior.k p.val)) (Y := ClosedCell (5-F.interior.k p.val))).comp
          continuous_subtype_val))
    exact Continuous.prodMk (Continuous.subtype_mk h1 _) (Continuous.subtype_mk h2 _)
  continuous_invFun := by
    have h1 : Continuous fun w : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) κ × CellBoundary (5-2) =>
        κ⁻¹ • (negTransport hk2).symm (w.1 : EuclideanSpace ℝ (Fin 2)) :=
      ((negTransport hk2).symm.continuous.comp (continuous_subtype_val.comp continuous_fst)).const_smul κ⁻¹
    have h2 : Continuous fun w : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) κ × CellBoundary (5-2) =>
        (posTransport hk2).symm (w.2 : EuclideanSpace ℝ (Fin (5-2))) :=
      (posTransport hk2).symm.continuous.comp (continuous_subtype_val.comp continuous_snd)
    exact Continuous.subtype_mk (Continuous.prodMk (Continuous.subtype_mk h1 _) (Continuous.subtype_mk h2 _)) _

/-- **Intertwining.** Through any `Φ` carrying the SAME-chart radial points onto the belt tube, the radial free-face
point of parameter `(x, y)` goes to the belt-tube point of parameter `(κ • T₂ x, T₃ y)`. -/
theorem belt_intertwining {k : ℕ} {hk : k ≤ 5} (hk2 : k = 2) {c c' : ℝ} (Dk : MorseChart 5 k hk c' fiveModel g)
    (D₂ : MorseChart 5 2 two_le_five c fiveModel g) (hχ : ∀ m, Dk.χ m = D₂.χ m) {κ ε : ℝ} (hκ : 0 < κ)
    (Φ : CappedCylinder (U:Set P) → CappedCylinder (U:Set P))
    (hΦ : ∀ w : BeltTubeDomain D₂, ‖w.1.val‖ ≤ κ →
      Φ (D₂.χ (recombine two_le_five w.1.val (Real.sqrt (‖w.1.val‖^2 + 2*ε) • w.2.val))) = (beltTubeMap D₂ w).val)
    (x : EuclideanSpace ℝ (Fin k)) (y : EuclideanSpace ℝ (Fin (5-k))) (hx : ‖x‖ ≤ 1)
    (w : BeltTubeDomain D₂) (hw1 : (w.1 : EuclideanSpace ℝ (Fin 2)) = κ • negTransport hk2 x)
    (hw2 : (w.2 : EuclideanSpace ℝ (Fin (5-2))) = posTransport hk2 y) :
    Φ (Dk.χ (recombine hk (κ • x) (Real.sqrt (κ^2*‖x‖^2 + 2*ε) • y))) = (beltTubeMap D₂ w).val := by
  subst hk2
  rw [negTransport_rfl] at hw1
  rw [posTransport_rfl] at hw2
  have hn : ‖(w.1 : EuclideanSpace ℝ (Fin 2))‖ = κ * ‖x‖ := by
    rw [hw1, norm_smul, Real.norm_eq_abs, abs_of_pos hκ]
  rw [← hΦ w (by rw [hn]; exact mul_le_of_le_one_right hκ.le hx), hχ, hn, hw1, hw2, mul_pow]

/-- The SAME-chart point in index-two coordinates. -/
theorem chart_transport {k : ℕ} {hk : k ≤ 5} (hk2 : k = 2) {c c' : ℝ} (Dk : MorseChart 5 k hk c' fiveModel g)
    (D₂ : MorseChart 5 2 two_le_five c fiveModel g) (hχ : ∀ m, Dk.χ m = D₂.χ m) (a b : ℝ)
    (x : EuclideanSpace ℝ (Fin k)) (y : EuclideanSpace ℝ (Fin (5-k))) :
    Dk.χ (recombine hk (a • x) (b • y)) =
      D₂.χ (recombine two_le_five (a • negTransport hk2 x) (b • posTransport hk2 y)) := by
  subst hk2
  rw [negTransport_rfl, posTransport_rfl, hχ]

end Generic

section Main
open ActualJointDeepTransport CrossingFreeFace
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {f₀ : P→ℝ} {f₁ : U→ℝ} {u v : ℝ}
  {N : Set (CappedCylinder (U:Set P))}

/-- **CP1 PROVED.** The actual crossing of the retained statement, with the parameter homeomorphism `Θ`, its pointwise
intertwining of `H` with the belt tube, and the unconditional correction. -/
theorem pointwiseParameterTarget_holds :
    pointwiseParameterTarget (U := U) (g := g) (f₀ := f₀) (f₁ := f₁) (u := u) (v := v) (N := N) := by
  intro A₀ F hends c hc c₃ G p hk2 hdome
  have hχ0 : ∀ m, (indexTwoChart F p hk2).χ m = (F.interior.D p.val).χ m :=
    fun m => toIndexTwo_χ (F.interior.D p.val) hk2 p.property m
  set D₂ := indexTwoChart F p hk2 with hD₂
  have hr := beltNormalRadius_pos D₂
  have hbot : ∀ x : P, g (bottom (U:Set P) x) = f₀ x := fun x =>
    congrFun (ActualIsolatedCriticalValueGap.original_bottom_restriction_eq A₀) x
  have htop : ∀ x : U, g (top (U:Set P) x) = f₁ x := fun x =>
    congrFun (ActualIsolatedCriticalValueGap.original_top_restriction_eq A₀) x
  obtain ⟨ρ, hρ, hρη, A, -, hone, S, -, hdeep, hend⟩ := radialSuspensionTarget_holds F hends c hc
    ((handleRadius D₂)^2) (by positivity) A₀.smooth A₀.sublevels hbot htop p hk2
  set E := S.endpointHomeomorph with hES
  have hupper (x : CappedCylinder (U : Set P)) : normalizedFamily A (x,1) ≤ 0 ↔ g x ≤ c+A.b/4 := by
    rw [hone x]; constructor <;> intro h <;> linarith
  have hiff (x : CappedCylinder (U : Set P)) : g (E x) ≤ c+A.b/4 ↔ normalizedFamily A (x,0) ≤ 0 :=
    (hupper (E x)).symm.trans (S.endpoint_sublevel_iff x)
  let e0 : ({x : CappedCylinder (U : Set P) | normalizedFamily A (x,0) ≤ 0} : Set _) ≃ₜ
      ({x : CappedCylinder (U : Set P) | g x ≤ c+A.b/4} : Set _) :=
    E.subtype (fun x => (hiff x).symm)
  let e : (A.cut.lowerSet ∪ range A.cut.allCellMap : Set (CappedCylinder (U:Set P))) ≃ₜ
      ({x : CappedCylinder (U:Set P) | g x ≤ c+A.b/4} : Set _) :=
    (controlledAllStrataPastingHomeomorph A).trans e0
  have hevalue (x) : (e x).val = E (controlledAllStrataPastingHomeomorph A x).val := rfl
  have hefix (x) (hx : g x.val ≤ c - A.b) : (e x).val = x.val := by
    calc (e x).val = E (controlledAllStrataPastingHomeomorph A x).val := hevalue x
         _ = E x.val := congrArg E (controlledAllStrataPastingHomeomorph_deep_fixed A x hx)
         _ = x.val := (hdeep x.val hx).1
  have heifix (y) (hy : g y.val ≤ c - A.b) : (e.symm y).val = y.val := by
    let x : (A.cut.lowerSet ∪ range A.cut.allCellMap : Set (CappedCylinder (U:Set P))) :=
      ⟨y.val, Or.inl (by change g y.val ≤ c - A.cut.δ; rw [A.cut_eq]; linarith [A.positive])⟩
    have hh : e x = y := Subtype.ext (hefix x hy)
    calc (e.symm y).val = (e.symm (e x)).val := congrArg (fun z => (e.symm z).val) hh.symm
         _ = x.val := congrArg Subtype.val (e.symm_apply_apply x)
         _ = y.val := rfl
  let a := (A.cut.unionHomeomorph A₀.smooth.continuous).trans e
  have halower (x : A.cut.lowerSet) :
      (a (A.cut.lowerCopy x)).val = (e ⟨x.val, Or.inl x.property⟩).val :=
    congrArg (fun z => (e z).val) (Subtype.ext (A.cut.unionHomeomorph_lower A₀.smooth.continuous x))
  have hacell (q : A.cut.cells) : (a (A.cut.cellCopy q)).val = (e ⟨A.cut.allCellMap q, Or.inr ⟨q, rfl⟩⟩).val :=
    congrArg (fun z => (e z).val) (Subtype.ext (A.cut.unionHomeomorph_cell A₀.smooth.continuous q))
  have halowerfix (x : A.cut.lowerSet) (hx : g x.val ≤ c - A.b) : (a (A.cut.lowerCopy x)).val = x.val := by
    rw [halower]; exact hefix ⟨x.val, Or.inl x.property⟩ hx
  have hlevel : CrossingFreeFaceLevel F c ρ A e p := by
    intro q hq
    have h1 := endpoint_level S _ (pasting_free_face_level A p q hq)
    have h2 := normalizedFamily_one A (S.endpointHomeomorph (controlledAllStrataPastingHomeomorph A
      ⟨A.cut.allCellMap ⟨.inl p, q⟩, Or.inr ⟨⟨.inl p, q⟩, rfl⟩⟩).val)
    show g (E (controlledAllStrataPastingHomeomorph A ⟨A.cut.allCellMap ⟨.inl p, q⟩, Or.inr ⟨⟨.inl p, q⟩, rfl⟩⟩).val) =
      c + A.b/4
    linarith
  have hcellLevel : ∀ q ∈ cutFreeFace F c p, g (a (A.cut.cellCopy ⟨.inl p, q⟩)).val = c + A.b/4 := by
    intro q hq; rw [hacell]; exact hlevel q hq
  have hb := A.positive
  have hbη : A.b ≤ (handleRadius D₂)^2 := A.small.trans hρη
  have hℓs : c + A.b/4 < c+(handleRadius D₂)^2/2 := by linarith
  have hε : (0:ℝ) < A.b/16 := by positivity
  have hlo : c + A.b/8 < c + A.b/4 - A.b/16 := by linarith
  have hshi : c+(handleRadius D₂)^2/2 < (c+(handleRadius D₂)^2/2 + c₃)/2 := by linarith
  have hsub : Icc (c + A.b/8) ((c+(handleRadius D₂)^2/2 + c₃)/2) ⊆ Ioo c c₃ :=
    fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hreg : ∀ x, g x ∈ Icc (c + A.b/8) ((c+(handleRadius D₂)^2/2 + c₃)/2) →
      ¬DifferentialGeometry.Topology.Morse.IsCriticalPointAt nativeModel g x :=
    fun x hx => G.native x (hsub hx)
  have hB : ∀ x : P, f₀ x ∈ Icc (c + A.b/8) ((c+(handleRadius D₂)^2/2 + c₃)/2) →
      ¬DifferentialGeometry.Topology.Morse.IsCriticalPointAt 𝓘(ℝ,Euclidean4) f₀ x :=
    fun x hx => G.bottomEnd x (hsub hx)
  have hT : ∀ x : U, f₁ x ∈ Icc (c + A.b/8) ((c+(handleRadius D₂)^2/2 + c₃)/2) →
      ¬DifferentialGeometry.Topology.Morse.IsCriticalPointAt 𝓘(ℝ,Euclidean4) f₁ x :=
    fun x hx => G.topEnd x (hsub hx)
  set κ := Real.sqrt (3*A.b/4) with hκdef
  have hκ : 0 < κ := Real.sqrt_pos.2 (by positivity)
  have hκr : κ < handleRadius D₂ := by
    rw [hκdef, Real.sqrt_lt' hr]; nlinarith
  obtain ⟨B, hBflow⟩ := radialBandTarget_holds A₀ F c p hk2 (c + A.b/8) ((c+(handleRadius D₂)^2/2 + c₃)/2)
    (c + A.b/4) κ hreg hB hT (by linarith) (by linarith) hℓs.le hshi hκ hκr
  have hs : c+(handleRadius D₂)^2/2 ∈ Icc (c + A.b/8) ((c+(handleRadius D₂)^2/2 + c₃)/2) :=
    ⟨by linarith, hshi.le⟩
  have hℓ : c + A.b/4 ∈ Icc (c + A.b/8) ((c+(handleRadius D₂)^2/2 + c₃)/2) := ⟨by linarith, by linarith⟩
  have hhi : (c+(handleRadius D₂)^2/2 + c₃)/2 ∈ Icc (c + A.b/8) ((c+(handleRadius D₂)^2/2 + c₃)/2) :=
    ⟨by linarith, le_rfl⟩
  obtain ⟨hψ1, hψ2, -, hfix, -, -, hends', -, hface, hface'⟩ := collarLaws_holds B D₂ hs hℓ hε hlo hℓs hshi
  obtain ⟨-, -, -, -, -, -, -, -, hdome', -, -⟩ := domeLeafTarget_holds D₂
  let ψ := collarHomeo B hε hlo hℓs hshi
  let H := a.trans ψ
  have hHdeep : ∀ x : A.cut.lowerSet, g x.val ≤ c - A.b → (H (A.cut.lowerCopy x)).val = x.val := by
    intro x hx
    have h1 := halowerfix x hx
    show (collarHomeo B hε hlo hℓs hshi (a (A.cut.lowerCopy x))).val = x.val
    rw [hfix _ (by rw [h1]; linarith), h1]
  have hχ : ∀ m, (A.DI p).χ m = D₂.χ m := fun m => by rw [(A.sameI p).1, hχ0]
  have hPpt := fun q (hq : q ∈ cutFreeFace F c p) => pasting_free_face_point A p q hq
  have he : ∀ q ∈ cutFreeFace F c p, (e ⟨A.cut.allCellMap ⟨.inl p, q⟩, Or.inr ⟨⟨.inl p, q⟩, rfl⟩⟩).val =
      E ((A.DI p).χ (freeFaceModel A p q)) := fun q hq => (hevalue _).trans (congrArg E (hPpt q hq).2)
  have hH : ∀ q ∈ cutFreeFace F c p, (H (A.cut.cellCopy ⟨.inl p, q⟩)).val =
      B.dynamics.flow (E ((A.DI p).χ (freeFaceModel A p q))) (c + A.b/4 - (c+(handleRadius D₂)^2/2)) := by
    intro q hq
    show (collarHomeo B hε hlo hℓs hshi (a (A.cut.cellCopy ⟨.inl p, q⟩))).val = _
    rw [hψ1, hcellLevel q hq, collarLift_ell hε, hacell, he q hq]
  have hlev : ∀ q ∈ cutFreeFace F c p,
      g (H (A.cut.cellCopy ⟨.inl p, q⟩)).val = c+(handleRadius D₂)^2/2 := by
    intro q hq
    show g (collarHomeo B hε hlo hℓs hshi (a (A.cut.cellCopy ⟨.inl p, q⟩))).val = _
    rw [hψ2, hcellLevel q hq, collarLift_ell hε]
  have hinj : ∀ q ∈ cutFreeFace F c p, ∀ q' ∈ cutFreeFace F c p,
      (H (A.cut.cellCopy ⟨.inl p, q⟩)).val = (H (A.cut.cellCopy ⟨.inl p, q'⟩)).val → q = q' := by
    intro q hq q' hq' hqq
    rw [hH q hq, hH q' hq'] at hqq
    have h1 : E ((A.DI p).χ (freeFaceModel A p q)) = E ((A.DI p).χ (freeFaceModel A p q')) := by
      rw [← flow_flow_neg B (E ((A.DI p).χ (freeFaceModel A p q))) (c + A.b/4 - (c+(handleRadius D₂)^2/2)),
        hqq, flow_flow_neg B]
    have h3 : nativeInteriorPoint A p ⟨_, (hPpt q hq).1⟩ = nativeInteriorPoint A p ⟨_, (hPpt q' hq').1⟩ :=
      E.injective h1
    exact freeFaceModel_injective A p q hq q' hq' (congrArg Subtype.val (nativeInteriorPoint_injective A p h3))
  have hcont : Continuous fun q : cutFreeFace F c p => (H (A.cut.cellCopy ⟨.inl p, q.val⟩)).val :=
    continuous_subtype_val.comp (H.continuous.comp ((continuous_adjunctionCell _ _).comp
      (continuous_sigmaMk.comp continuous_subtype_val)))
  have hclosed : IsClosed (cutFreeFace F c p) :=
    isClosed_eq (continuous_norm.comp (continuous_subtype_val.comp continuous_snd)) continuous_const
  have : CompactSpace (cutFreeFace F c p) := isCompact_iff_compactSpace.1 hclosed.isCompact
  have hemb : IsClosedEmbedding (freeFaceLevelMap A H p hlev) :=
    Continuous.isClosedEmbedding (Continuous.subtype_mk hcont _)
      (fun q q' hqq => Subtype.ext (hinj q.1 q.2 q'.1 q'.2 (by have h := congrArg Subtype.val hqq; exact h)))
  have hrange : range (freeFaceLevelMap A H p hlev) = freeFaceLevelImage A H p := by
    ext z; constructor
    · rintro ⟨q, rfl⟩; exact ⟨q.1, q.2, rfl⟩
    · rintro ⟨q, hq, hz⟩; exact ⟨⟨q, hq⟩, Subtype.ext hz.symm⟩
  have hεb : (A.qI p).ε = A.b/4 := (A.ratiosI p).1
  have hr2 : (A.qI p).r^2 = A.b/4 := by rw [(A.ratiosI p).2.1, div_pow, Real.sq_sqrt hb.le]; ring
  have hκ2 : κ^2 = 2*(A.qI p).ε+(A.qI p).r^2 := by
    rw [hκdef, Real.sq_sqrt (by positivity), hεb, hr2]; ring
  have hκ' : Real.sqrt (2*(A.qI p).ε+(A.qI p).r^2) = κ := by rw [← hκ2, Real.sqrt_sq hκ.le]
  let Φ : CappedCylinder (U:Set P) → CappedCylinder (U:Set P) :=
    fun x => B.dynamics.flow x (c + A.b/4 - (c+(handleRadius D₂)^2/2))
  have hΦ : ∀ w : BeltTubeDomain D₂, ‖w.1.val‖ ≤ κ →
      Φ (D₂.χ (recombine two_le_five w.1.val (Real.sqrt (‖w.1.val‖^2 + 2*(A.qI p).ε) • w.2.val))) =
        (beltTubeMap D₂ w).val := by
    intro w hw
    have h1 := hBflow w.1.val w.2.val hw w.2.property (c + A.b/4) (c + A.b/4 - (c+(handleRadius D₂)^2/2))
      ⟨le_rfl, hℓs.le⟩ (by rw [sub_sub_cancel]; exact ⟨hℓs.le, le_rfl⟩)
    have h2 : radialBandPoint D₂ w.1.val w.2.val (c + A.b/4) =
        D₂.χ (recombine two_le_five w.1.val (Real.sqrt (‖w.1.val‖^2 + 2*(A.qI p).ε) • w.2.val)) := by
      show D₂.χ (recombine two_le_five w.1.val (Real.sqrt (‖w.1.val‖^2 + 2*(c + A.b/4 - c)) • w.2.val)) = _
      rw [hεb, show 2*(c + A.b/4 - c) = 2*(A.b/4) by ring]
    rw [← h2]
    show B.dynamics.flow (radialBandPoint D₂ w.1.val w.2.val (c + A.b/4)) _ = _
    rw [h1, sub_sub_cancel]
    show D₂.χ (recombine two_le_five w.1.val
        (Real.sqrt (‖w.1.val‖^2 + 2*((c+(handleRadius D₂)^2/2) - c)) • w.2.val)) =
      D₂.χ (recombine two_le_five w.1.val (Real.sqrt ((handleRadius D₂)^2 + ‖w.1.val‖^2) • w.2.val))
    rw [show ‖w.1.val‖^2 + 2*((c+(handleRadius D₂)^2/2) - c) = (handleRadius D₂)^2 + ‖w.1.val‖^2 by ring]
  -- CP1: the parameter homeomorphism and the pointwise intertwining
  have hbelt : ∀ q ∈ cutFreeFace F c p, ∀ w : BeltTubeDomain D₂,
      (w.1 : EuclideanSpace ℝ (Fin 2)) = κ • negTransport hk2 (q.1 : EuclideanSpace ℝ (Fin (F.interior.k p.val))) →
      (w.2 : EuclideanSpace ℝ (Fin (5-2))) = posTransport hk2 (q.2 : EuclideanSpace ℝ (Fin (5-F.interior.k p.val))) →
      (H (A.cut.cellCopy ⟨.inl p, q⟩)).val = (beltTubeMap D₂ w).val := by
    intro q hq w hw1 hw2
    rw [hH q hq, hend q hq, hκ', ← hκ2]
    exact belt_intertwining hk2 (A.DI p) D₂ hχ hκ Φ hΦ _ _ q.1.property w hw1 hw2
  have hPI : ParameterIntertwining F A p hk2 κ H :=
    ⟨freeFaceParameter F c p hk2 hκ, fun _ => ⟨rfl, rfl⟩, fun _ => ⟨rfl, rfl⟩,
      fun q w hw1 hw2 => hbelt q.val q.property w hw1 (congrArg Subtype.val hw2)⟩
  have himg : freeFaceLevelImage A H p = domeSubtube D₂ κ := by
    ext z
    have hiff' := free_image_iff hk2 (A.DI p) D₂ hχ hκ hκr Φ hΦ z.val
    constructor
    · rintro ⟨q, hq, hz⟩
      refine hiff'.1 ⟨q.1.val, q.2.val, q.1.property, hq, ?_⟩
      rw [hz, hH q hq, hend q hq, hκ', hκ2]
    · intro hz
      obtain ⟨x, y, hx, hy, hzx⟩ := hiff'.2 hz
      let q : cellSpace F c (.inl p) := (⟨x, hx⟩, ⟨y, hy.le⟩)
      have hq : q ∈ cutFreeFace F c p := hy
      refine ⟨q, hq, ?_⟩
      rw [hzx, hH q hq, hend q hq, hκ', hκ2]
  let K : unitInterval → (FullLevel U g (c+(handleRadius D₂)^2/2) ≃ₜ FullLevel U g (c+(handleRadius D₂)^2/2)) :=
    fun _ => Homeomorph.refl _
  have hK : IsLevelIsotopy K := ⟨rfl, continuous_snd, continuous_snd, fun _ _ => ⟨Iff.rfl, Iff.rfl⟩⟩
  have hK1 : K 1 '' freeFaceLevelImage A H p = domeSubtube D₂ κ := by
    rw [himg]; exact image_id _
  have hcond := conditionalCorrection_holds A B D₂ (A.b/16) H p hlo (by linarith) hshi.le (by linarith) hHdeep hlev
  obtain ⟨J, hJ1, hJ2, hJ3, hJ4⟩ := hcond κ K hκ hκr hK hK1
  refine ⟨ρ, A, S, E, e, a, hρ, hρη, rfl, hevalue, hefix, heifix, hdeep, fun z => rfl, halowerfix, hacell, hlevel,
    hℓs, _, _, _, B, A.b/16, hs, hℓ, hhi, hε, hlo, hshi, hsub, by linarith,
    has_band_belt_framed_transport B D₂ hs _ hhi, openFaceCollar_holds B D₂ _, ψ, H,
    collarLaws_holds B D₂ hs hℓ hε hlo hℓs hshi, fun z => rfl,
    hHdeep, ?_, ?_, fun w => hdome' w, fun z => hends' (a z), hχ, fun q hq => (hPpt q hq).2, he, hH,
    ⟨hlev, hemb, hrange⟩, fun q hq => freeFaceModel_coords A p q hq,
    fun q hq q' hq' => freeFaceModel_injective A p q hq q' hq',
    ⟨κ, K, J, hκ, hκr, hK, hK1, hJ1, hJ2, hJ3, hJ4⟩, fun _ => hPI⟩
  · intro w
    show collarHomeo B hε hlo hℓs hshi (a (a.symm _)) = _
    rw [Homeomorph.apply_symm_apply]
    exact Subtype.ext (hface w)
  · intro w
    show a.symm ((collarHomeo B hε hlo hℓs hshi).symm _) = _
    congr 1
    exact Subtype.ext (hface' w)

/-- **CP2 PROVED.** ONE actual `CommonCrossing F c η` whose `homeo` is the composite `E ∘ P ∘ cut` of ONE actual radial
suspension `S`, with the exact pointwise laws before and after ONE band transport `B`. -/
theorem pointwiseMarkedCrossingTarget_holds :
    pointwiseMarkedCrossingTarget (U := U) (g := g) (f₀ := f₀) (f₁ := f₁) (u := u) (v := v) (N := N) := by
  intro A₀ F hends c hc c₃ G p hk2 hdome η hη
  have hχ0 : ∀ m, (indexTwoChart F p hk2).χ m = (F.interior.D p.val).χ m :=
    fun m => toIndexTwo_χ (F.interior.D p.val) hk2 p.property m
  set D₂ := indexTwoChart F p hk2 with hD₂
  have hr := beltNormalRadius_pos D₂
  have hbot : ∀ x : P, g (bottom (U:Set P) x) = f₀ x := fun x =>
    congrFun (ActualIsolatedCriticalValueGap.original_bottom_restriction_eq A₀) x
  have htop : ∀ x : U, g (top (U:Set P) x) = f₁ x := fun x =>
    congrFun (ActualIsolatedCriticalValueGap.original_top_restriction_eq A₀) x
  obtain ⟨ρ, hρ, hρmin, A, -, hone, S, hact, hdeep, hend⟩ := radialSuspensionTarget_holds F hends c hc
    (min η ((handleRadius D₂)^2)) (lt_min hη (by positivity)) A₀.smooth A₀.sublevels hbot htop p hk2
  have hρη1 : ρ ≤ η := hρmin.trans (min_le_left _ _)
  have hρη : ρ ≤ (handleRadius D₂)^2 := hρmin.trans (min_le_right _ _)
  set E := S.endpointHomeomorph with hES
  have hupper (x : CappedCylinder (U : Set P)) : normalizedFamily A (x,1) ≤ 0 ↔ g x ≤ c+A.b/4 := by
    rw [hone x]; constructor <;> intro h <;> linarith
  have hiff (x : CappedCylinder (U : Set P)) : g (E x) ≤ c+A.b/4 ↔ normalizedFamily A (x,0) ≤ 0 :=
    (hupper (E x)).symm.trans (S.endpoint_sublevel_iff x)
  let e0 : ({x : CappedCylinder (U : Set P) | normalizedFamily A (x,0) ≤ 0} : Set _) ≃ₜ
      ({x : CappedCylinder (U : Set P) | g x ≤ c+A.b/4} : Set _) :=
    E.subtype (fun x => (hiff x).symm)
  let e : (A.cut.lowerSet ∪ range A.cut.allCellMap : Set (CappedCylinder (U:Set P))) ≃ₜ
      ({x : CappedCylinder (U:Set P) | g x ≤ c+A.b/4} : Set _) :=
    (controlledAllStrataPastingHomeomorph A).trans e0
  have hevalue (x) : (e x).val = E (controlledAllStrataPastingHomeomorph A x).val := rfl
  have hefix (x) (hx : g x.val ≤ c - A.b) : (e x).val = x.val := by
    calc (e x).val = E (controlledAllStrataPastingHomeomorph A x).val := hevalue x
         _ = E x.val := congrArg E (controlledAllStrataPastingHomeomorph_deep_fixed A x hx)
         _ = x.val := (hdeep x.val hx).1
  have heifix (y) (hy : g y.val ≤ c - A.b) : (e.symm y).val = y.val := by
    let x : (A.cut.lowerSet ∪ range A.cut.allCellMap : Set (CappedCylinder (U:Set P))) :=
      ⟨y.val, Or.inl (by change g y.val ≤ c - A.cut.δ; rw [A.cut_eq]; linarith [A.positive])⟩
    have hh : e x = y := Subtype.ext (hefix x hy)
    calc (e.symm y).val = (e.symm (e x)).val := congrArg (fun z => (e.symm z).val) hh.symm
         _ = x.val := congrArg Subtype.val (e.symm_apply_apply x)
         _ = y.val := rfl
  let a := (A.cut.unionHomeomorph A₀.smooth.continuous).trans e
  have halower (x : A.cut.lowerSet) :
      (a (A.cut.lowerCopy x)).val = (e ⟨x.val, Or.inl x.property⟩).val :=
    congrArg (fun z => (e z).val) (Subtype.ext (A.cut.unionHomeomorph_lower A₀.smooth.continuous x))
  have hacell (q : A.cut.cells) : (a (A.cut.cellCopy q)).val = (e ⟨A.cut.allCellMap q, Or.inr ⟨q, rfl⟩⟩).val :=
    congrArg (fun z => (e z).val) (Subtype.ext (A.cut.unionHomeomorph_cell A₀.smooth.continuous q))
  have halowerfix (x : A.cut.lowerSet) (hx : g x.val ≤ c - A.b) : (a (A.cut.lowerCopy x)).val = x.val := by
    rw [halower]; exact hefix ⟨x.val, Or.inl x.property⟩ hx
  -- the physical ends of THIS crossing, as in `exists_actual_relative_all_cell_attachment`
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
  have hlevel : CrossingFreeFaceLevel F c ρ A e p := by
    intro q hq
    have h1 := endpoint_level S _ (pasting_free_face_level A p q hq)
    have h2 := normalizedFamily_one A (S.endpointHomeomorph (controlledAllStrataPastingHomeomorph A
      ⟨A.cut.allCellMap ⟨.inl p, q⟩, Or.inr ⟨⟨.inl p, q⟩, rfl⟩⟩).val)
    show g (E (controlledAllStrataPastingHomeomorph A ⟨A.cut.allCellMap ⟨.inl p, q⟩, Or.inr ⟨⟨.inl p, q⟩, rfl⟩⟩).val) =
      c + A.b/4
    linarith
  have hcellLevel : ∀ q ∈ cutFreeFace F c p, g (a (A.cut.cellCopy ⟨.inl p, q⟩)).val = c + A.b/4 := by
    intro q hq; rw [hacell]; exact hlevel q hq
  have hb := A.positive
  have hbη : A.b ≤ (handleRadius D₂)^2 := A.small.trans hρη
  have hℓs : c + A.b/4 < c+(handleRadius D₂)^2/2 := by linarith
  have hε : (0:ℝ) < A.b/16 := by positivity
  have hlo : c + A.b/8 < c + A.b/4 - A.b/16 := by linarith
  have hshi : c+(handleRadius D₂)^2/2 < (c+(handleRadius D₂)^2/2 + c₃)/2 := by linarith
  have hsub : Icc (c + A.b/8) ((c+(handleRadius D₂)^2/2 + c₃)/2) ⊆ Ioo c c₃ :=
    fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hreg : ∀ x, g x ∈ Icc (c + A.b/8) ((c+(handleRadius D₂)^2/2 + c₃)/2) →
      ¬DifferentialGeometry.Topology.Morse.IsCriticalPointAt nativeModel g x :=
    fun x hx => G.native x (hsub hx)
  have hB : ∀ x : P, f₀ x ∈ Icc (c + A.b/8) ((c+(handleRadius D₂)^2/2 + c₃)/2) →
      ¬DifferentialGeometry.Topology.Morse.IsCriticalPointAt 𝓘(ℝ,Euclidean4) f₀ x :=
    fun x hx => G.bottomEnd x (hsub hx)
  have hT : ∀ x : U, f₁ x ∈ Icc (c + A.b/8) ((c+(handleRadius D₂)^2/2 + c₃)/2) →
      ¬DifferentialGeometry.Topology.Morse.IsCriticalPointAt 𝓘(ℝ,Euclidean4) f₁ x :=
    fun x hx => G.topEnd x (hsub hx)
  set κ := Real.sqrt (3*A.b/4) with hκdef
  have hκ : 0 < κ := Real.sqrt_pos.2 (by positivity)
  have hκr : κ < handleRadius D₂ := by
    rw [hκdef, Real.sqrt_lt' hr]; nlinarith
  obtain ⟨B, hBflow⟩ := radialBandTarget_holds A₀ F c p hk2 (c + A.b/8) ((c+(handleRadius D₂)^2/2 + c₃)/2)
    (c + A.b/4) κ hreg hB hT (by linarith) (by linarith) hℓs.le hshi hκ hκr
  have hs : c+(handleRadius D₂)^2/2 ∈ Icc (c + A.b/8) ((c+(handleRadius D₂)^2/2 + c₃)/2) :=
    ⟨by linarith, hshi.le⟩
  have hℓ : c + A.b/4 ∈ Icc (c + A.b/8) ((c+(handleRadius D₂)^2/2 + c₃)/2) := ⟨by linarith, by linarith⟩
  have hhi : (c+(handleRadius D₂)^2/2 + c₃)/2 ∈ Icc (c + A.b/8) ((c+(handleRadius D₂)^2/2 + c₃)/2) :=
    ⟨by linarith, le_rfl⟩
  obtain ⟨hψ1, hψ2, -, hfix, -, -, hends', -, hface, hface'⟩ := collarLaws_holds B D₂ hs hℓ hε hlo hℓs hshi
  obtain ⟨-, -, -, -, -, -, -, -, hdome', -, -⟩ := domeLeafTarget_holds D₂
  let ψ := collarHomeo B hε hlo hℓs hshi
  let H := a.trans ψ
  have hHdeep : ∀ x : A.cut.lowerSet, g x.val ≤ c - A.b → (H (A.cut.lowerCopy x)).val = x.val := by
    intro x hx
    have h1 := halowerfix x hx
    show (collarHomeo B hε hlo hℓs hshi (a (A.cut.lowerCopy x))).val = x.val
    rw [hfix _ (by rw [h1]; linarith), h1]
  have hχ : ∀ m, (A.DI p).χ m = D₂.χ m := fun m => by rw [(A.sameI p).1, hχ0]
  have hPpt := fun q (hq : q ∈ cutFreeFace F c p) => pasting_free_face_point A p q hq
  have he : ∀ q ∈ cutFreeFace F c p, (e ⟨A.cut.allCellMap ⟨.inl p, q⟩, Or.inr ⟨⟨.inl p, q⟩, rfl⟩⟩).val =
      E ((A.DI p).χ (freeFaceModel A p q)) := fun q hq => (hevalue _).trans (congrArg E (hPpt q hq).2)
  have hH : ∀ q ∈ cutFreeFace F c p, (H (A.cut.cellCopy ⟨.inl p, q⟩)).val =
      B.dynamics.flow (E ((A.DI p).χ (freeFaceModel A p q))) (c + A.b/4 - (c+(handleRadius D₂)^2/2)) := by
    intro q hq
    show (collarHomeo B hε hlo hℓs hshi (a (A.cut.cellCopy ⟨.inl p, q⟩))).val = _
    rw [hψ1, hcellLevel q hq, collarLift_ell hε, hacell, he q hq]
  have hlev : ∀ q ∈ cutFreeFace F c p,
      g (H (A.cut.cellCopy ⟨.inl p, q⟩)).val = c+(handleRadius D₂)^2/2 := by
    intro q hq
    show g (collarHomeo B hε hlo hℓs hshi (a (A.cut.cellCopy ⟨.inl p, q⟩))).val = _
    rw [hψ2, hcellLevel q hq, collarLift_ell hε]
  have hinj : ∀ q ∈ cutFreeFace F c p, ∀ q' ∈ cutFreeFace F c p,
      (H (A.cut.cellCopy ⟨.inl p, q⟩)).val = (H (A.cut.cellCopy ⟨.inl p, q'⟩)).val → q = q' := by
    intro q hq q' hq' hqq
    rw [hH q hq, hH q' hq'] at hqq
    have h1 : E ((A.DI p).χ (freeFaceModel A p q)) = E ((A.DI p).χ (freeFaceModel A p q')) := by
      rw [← flow_flow_neg B (E ((A.DI p).χ (freeFaceModel A p q))) (c + A.b/4 - (c+(handleRadius D₂)^2/2)),
        hqq, flow_flow_neg B]
    have h3 : nativeInteriorPoint A p ⟨_, (hPpt q hq).1⟩ = nativeInteriorPoint A p ⟨_, (hPpt q' hq').1⟩ :=
      E.injective h1
    exact freeFaceModel_injective A p q hq q' hq' (congrArg Subtype.val (nativeInteriorPoint_injective A p h3))
  have hcont : Continuous fun q : cutFreeFace F c p => (H (A.cut.cellCopy ⟨.inl p, q.val⟩)).val :=
    continuous_subtype_val.comp (H.continuous.comp ((continuous_adjunctionCell _ _).comp
      (continuous_sigmaMk.comp continuous_subtype_val)))
  have hclosed : IsClosed (cutFreeFace F c p) :=
    isClosed_eq (continuous_norm.comp (continuous_subtype_val.comp continuous_snd)) continuous_const
  have : CompactSpace (cutFreeFace F c p) := isCompact_iff_compactSpace.1 hclosed.isCompact
  have hemb : IsClosedEmbedding (freeFaceLevelMap A H p hlev) :=
    Continuous.isClosedEmbedding (Continuous.subtype_mk hcont _)
      (fun q q' hqq => Subtype.ext (hinj q.1 q.2 q'.1 q'.2 (by have h := congrArg Subtype.val hqq; exact h)))
  have hrange : range (freeFaceLevelMap A H p hlev) = freeFaceLevelImage A H p := by
    ext z; constructor
    · rintro ⟨q, rfl⟩; exact ⟨q.1, q.2, rfl⟩
    · rintro ⟨q, hq, hz⟩; exact ⟨⟨q, hq⟩, Subtype.ext hz.symm⟩
  have hεb : (A.qI p).ε = A.b/4 := (A.ratiosI p).1
  have hr2 : (A.qI p).r^2 = A.b/4 := by rw [(A.ratiosI p).2.1, div_pow, Real.sq_sqrt hb.le]; ring
  have hκ2 : κ^2 = 2*(A.qI p).ε+(A.qI p).r^2 := by
    rw [hκdef, Real.sq_sqrt (by positivity), hεb, hr2]; ring
  have hκ' : Real.sqrt (2*(A.qI p).ε+(A.qI p).r^2) = κ := by rw [← hκ2, Real.sqrt_sq hκ.le]
  let Φ : CappedCylinder (U:Set P) → CappedCylinder (U:Set P) :=
    fun x => B.dynamics.flow x (c + A.b/4 - (c+(handleRadius D₂)^2/2))
  have hΦ : ∀ w : BeltTubeDomain D₂, ‖w.1.val‖ ≤ κ →
      Φ (D₂.χ (recombine two_le_five w.1.val (Real.sqrt (‖w.1.val‖^2 + 2*(A.qI p).ε) • w.2.val))) =
        (beltTubeMap D₂ w).val := by
    intro w hw
    have h1 := hBflow w.1.val w.2.val hw w.2.property (c + A.b/4) (c + A.b/4 - (c+(handleRadius D₂)^2/2))
      ⟨le_rfl, hℓs.le⟩ (by rw [sub_sub_cancel]; exact ⟨hℓs.le, le_rfl⟩)
    have h2 : radialBandPoint D₂ w.1.val w.2.val (c + A.b/4) =
        D₂.χ (recombine two_le_five w.1.val (Real.sqrt (‖w.1.val‖^2 + 2*(A.qI p).ε) • w.2.val)) := by
      show D₂.χ (recombine two_le_five w.1.val (Real.sqrt (‖w.1.val‖^2 + 2*(c + A.b/4 - c)) • w.2.val)) = _
      rw [hεb, show 2*(c + A.b/4 - c) = 2*(A.b/4) by ring]
    rw [← h2]
    show B.dynamics.flow (radialBandPoint D₂ w.1.val w.2.val (c + A.b/4)) _ = _
    rw [h1, sub_sub_cancel]
    show D₂.χ (recombine two_le_five w.1.val
        (Real.sqrt (‖w.1.val‖^2 + 2*((c+(handleRadius D₂)^2/2) - c)) • w.2.val)) =
      D₂.χ (recombine two_le_five w.1.val (Real.sqrt ((handleRadius D₂)^2 + ‖w.1.val‖^2) • w.2.val))
    rw [show ‖w.1.val‖^2 + 2*((c+(handleRadius D₂)^2/2) - c) = (handleRadius D₂)^2 + ‖w.1.val‖^2 by ring]
  -- CP1: the parameter homeomorphism and the pointwise intertwining
  have hbelt : ∀ q ∈ cutFreeFace F c p, ∀ w : BeltTubeDomain D₂,
      (w.1 : EuclideanSpace ℝ (Fin 2)) = κ • negTransport hk2 (q.1 : EuclideanSpace ℝ (Fin (F.interior.k p.val))) →
      (w.2 : EuclideanSpace ℝ (Fin (5-2))) = posTransport hk2 (q.2 : EuclideanSpace ℝ (Fin (5-F.interior.k p.val))) →
      (H (A.cut.cellCopy ⟨.inl p, q⟩)).val = (beltTubeMap D₂ w).val := by
    intro q hq w hw1 hw2
    rw [hH q hq, hend q hq, hκ', ← hκ2]
    exact belt_intertwining hk2 (A.DI p) D₂ hχ hκ Φ hΦ _ _ q.1.property w hw1 hw2
  have hPI : ParameterIntertwining F A p hk2 κ H :=
    ⟨freeFaceParameter F c p hk2 hκ, fun _ => ⟨rfl, rfl⟩, fun _ => ⟨rfl, rfl⟩,
      fun q w hw1 hw2 => hbelt q.val q.property w hw1 (congrArg Subtype.val hw2)⟩
  have himg : freeFaceLevelImage A H p = domeSubtube D₂ κ := by
    ext z
    have hiff' := free_image_iff hk2 (A.DI p) D₂ hχ hκ hκr Φ hΦ z.val
    constructor
    · rintro ⟨q, hq, hz⟩
      refine hiff'.1 ⟨q.1.val, q.2.val, q.1.property, hq, ?_⟩
      rw [hz, hH q hq, hend q hq, hκ', hκ2]
    · intro hz
      obtain ⟨x, y, hx, hy, hzx⟩ := hiff'.2 hz
      let q : cellSpace F c (.inl p) := (⟨x, hx⟩, ⟨y, hy.le⟩)
      have hq : q ∈ cutFreeFace F c p := hy
      refine ⟨q, hq, ?_⟩
      rw [hzx, hH q hq, hend q hq, hκ', hκ2]
  let K : unitInterval → (FullLevel U g (c+(handleRadius D₂)^2/2) ≃ₜ FullLevel U g (c+(handleRadius D₂)^2/2)) :=
    fun _ => Homeomorph.refl _
  have hK : IsLevelIsotopy K := ⟨rfl, continuous_snd, continuous_snd, fun _ _ => ⟨Iff.rfl, Iff.rfl⟩⟩
  have hK1 : K 1 '' freeFaceLevelImage A H p = domeSubtube D₂ κ := by
    rw [himg]; exact image_id _
  have hcond := conditionalCorrection_holds A B D₂ (A.b/16) H p hlo (by linarith) hshi.le (by linarith) hHdeep hlev
  obtain ⟨J, hJ1, hJ2, hJ3, hJ4⟩ := hcond κ K hκ hκr hK hK1
  -- exact constants and the pointwise laws BEFORE and AFTER absorption
  have h2er : 2*(A.qI p).ε+(A.qI p).r^2 = 3*A.b/4 := by rw [hεb, hr2]; ring
  have h2e : 2*(A.qI p).ε = A.b/2 := by rw [hεb]; ring
  have hbefore : ∀ q ∈ cutFreeFace F c p, (a (A.cut.cellCopy ⟨.inl p, q⟩)).val =
      (A.DI p).χ (recombine (F.interior.hk p.val)
        (Real.sqrt (3*A.b/4) • (q.1 : EuclideanSpace ℝ (Fin (F.interior.k p.val))))
        (Real.sqrt (3*A.b/4*‖(q.1 : EuclideanSpace ℝ (Fin (F.interior.k p.val)))‖^2 + A.b/2) •
          (q.2 : EuclideanSpace ℝ (Fin (5-F.interior.k p.val))))) := by
    intro q hq
    rw [hacell, he q hq, hend q hq, h2er, h2e]
  have hbefore2 : ∀ q ∈ cutFreeFace F c p, (a (A.cut.cellCopy ⟨.inl p, q⟩)).val =
      D₂.χ (recombine two_le_five
        (Real.sqrt (3*A.b/4) • negTransport hk2 (q.1 : EuclideanSpace ℝ (Fin (F.interior.k p.val))))
        (Real.sqrt (3*A.b/4*‖(q.1 : EuclideanSpace ℝ (Fin (F.interior.k p.val)))‖^2 + A.b/2) •
          posTransport hk2 (q.2 : EuclideanSpace ℝ (Fin (5-F.interior.k p.val))))) :=
    fun q hq => (hbefore q hq).trans (chart_transport hk2 (A.DI p) D₂ hχ _ _ _ _)
  have hafter : ∀ q ∈ cutFreeFace F c p, (H (A.cut.cellCopy ⟨.inl p, q⟩)).val =
      B.dynamics.flow (a (A.cut.cellCopy ⟨.inl p, q⟩)).val (c + A.b/4 - (c+(handleRadius D₂)^2/2)) := by
    intro q hq
    show (collarHomeo B hε hlo hℓs hshi (a (A.cut.cellCopy ⟨.inl p, q⟩))).val = _
    rw [hψ1, hcellLevel q hq, collarLift_ell hε]
  -- the SAME crossing, packaged
  let C : CommonCrossing F c η := ⟨ρ, hρ, hρη1, A, a, halowerfix, haends⟩
  refine ⟨C, S, fun z => rfl, hact, hdeep, hρη1, A.small.trans hρη1, hρη, hεb, hr2,
    congrArg Real.sqrt h2er, hκ, hκr, hχ, hbefore, hbefore2, hcellLevel,
    hℓs, _, _, _, B, A.b/16, hs, hℓ, hhi, hε, hlo, hshi, hsub, by linarith,
    has_band_belt_framed_transport B D₂ hs _ hhi, openFaceCollar_holds B D₂ _, ψ, H,
    collarLaws_holds B D₂ hs hℓ hε hlo hℓs hshi, fun z => rfl, hHdeep, fun z => hends' (a z),
    hafter, hlev, hbelt, himg, hPI, ⟨κ, K, J, hκ, hκr, hK, hK1, hJ1, hJ2, hJ3, hJ4⟩⟩
end Main

end Poincare4D.ActualPointwiseMarkedCrossing

#print axioms Poincare4D.ActualPointwiseMarkedCrossing.freeFaceParameter
#print axioms Poincare4D.ActualPointwiseMarkedCrossing.belt_intertwining
#print axioms Poincare4D.ActualPointwiseMarkedCrossing.pointwiseParameterTarget_holds
#print axioms Poincare4D.ActualPointwiseMarkedCrossing.pointwiseMarkedCrossingTarget_holds
