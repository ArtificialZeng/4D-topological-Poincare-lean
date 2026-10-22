import RadialSuspension

/-!
# CL-ACTUAL-FREE-FACE-LEVEL-ISOTOPY: L5, the ORIGINAL unconditional tube correction

Proves the UNCHANGED raw consumer `Poincare4D.ActualTubeCorrection.fullTubeCorrectionTarget` (frozen at `c6fe32ba7`)
for the ACTUAL index-two point `p` (`k(p) = 2`, `D₂ = indexTwoChart F p hk2`).

1. **Suspension.** `S` is the actual radial suspension of L2/L3 (`radialSuspensionTarget_holds`), with
   `η = r(D₂)²`. The crossing `e = e0 ∘ P` and `a = e ∘ cut` are rebuilt from it EXACTLY as in c249
   (`exists_actual_relative_all_cell_attachment` composite). All old laws and L2c-i are re-derived.
2. **Band.** `B` is the L4 same-chart radial band transport (`radialBandTarget_holds`) on
   `[c + b/8, (s + c₃)/2]`, with `h₀ = c + b/4` and `κ = √(3b/4) < r(D₂)`. `ψ`, `H`, the collar laws, the open face
   collar and `HasBandBeltFramedTransport` come from the generic lemmas.
3. **Image.** On the cut free face, `H = B.flow(ℓ − s) ∘ E ∘ χ ∘ freeFaceModel`.
   - `E` sends the free-face point to `χ(κx, √(κ²‖x‖² + 2ε) y)` (L3).
   - `B` lifts it to `χ(κx, √(κ²‖x‖² + r²) y) = beltTubeMap D₂ (κx, y)` (L4).
   - `free_image_iff` (index transport along `k = 2`, `x ↔ κ⁻¹ n`) gives the LITERAL equality
     `freeFaceLevelImage A H p = domeSubtube D₂ κ`.
4. **Correction.** `K t = id` is a level isotopy. `conditionalCorrection_holds` (W11 CP2) produces `J` and
   `FreeFaceTubeCorrection`.

No isotopy, tube matching, correction, flow or radial law is an input.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 400000
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.ActualFreeFaceLevelIsotopy
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment DifferentialGeometry.Topology.Morse.ManifoldCellAttachment
open ProperCobordism NativeComparisonTransport CountableMorseSupplier RegularLevelSmoothTransport
open ProperJointHandles AllStrataCommonCut ActualJointRoundingContract HCAllStrataCriticalValueContract
open ControlledAllStrataAttachment ActualJointGlobalRegularFamily NativeJointSuspension
open ProperMorseHandleAttachment ProperMorseHandleCharts ActualSmoothMorseNormalProducts ActualMorseLevelSpheres
open ActualRegularMiddleLevelBoundary FramedSphereTransport ActualCommonLevelPair RelativeMarkedTrace
open SingleCrossingThickOverlap ActualNativeInteriorPair ActualTubeCorrection

section ImageGeneric
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
attribute [local instance] CappedBoundary.cappedChartedSpace
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {c : ℝ}

/-- The literal image identity, after transporting the index along `k = 2`: the radial free-face points of radius
`κ` correspond exactly to the closed dome sub-tube of radius `κ`, through any map `Φ` that carries the SAME-chart
radial points onto the belt tube. -/
theorem free_image_iff {k : ℕ} {hk : k ≤ 5} (hk2 : k = 2) {c' : ℝ} (Dk : MorseChart 5 k hk c' fiveModel g)
    (D₂ : MorseChart 5 2 two_le_five c fiveModel g) (hχ : ∀ m, Dk.χ m = D₂.χ m) {κ ε : ℝ} (hκ : 0 < κ)
    (hκr : κ < handleRadius D₂) (Φ : CappedCylinder (U:Set P) → CappedCylinder (U:Set P))
    (hΦ : ∀ w : BeltTubeDomain D₂, ‖w.1.val‖ ≤ κ →
      Φ (D₂.χ (recombine two_le_five w.1.val (Real.sqrt (‖w.1.val‖^2 + 2*ε) • w.2.val))) = (beltTubeMap D₂ w).val)
    (z : CappedCylinder (U:Set P)) :
    (∃ (x : EuclideanSpace ℝ (Fin k)) (y : EuclideanSpace ℝ (Fin (5-k))), ‖x‖ ≤ 1 ∧ ‖y‖ = 1 ∧
      z = Φ (Dk.χ (recombine hk (κ • x) (Real.sqrt (κ^2*‖x‖^2 + 2*ε) • y)))) ↔
    (∃ w : BeltTubeDomain D₂, ‖w.1.val‖ ≤ κ ∧ z = (beltTubeMap D₂ w).val) := by
  subst hk2
  constructor
  · rintro ⟨x, y, hx, hy, rfl⟩
    have hn : ‖κ • x‖ ≤ κ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hκ]; nlinarith [norm_nonneg x]
    let w : BeltTubeDomain D₂ := (⟨κ • x, lt_of_le_of_lt hn hκr⟩, ⟨y, hy⟩)
    refine ⟨w, hn, ?_⟩
    rw [← hΦ w hn, hχ]
    show Φ (D₂.χ (recombine two_le_five (κ • x) (Real.sqrt (κ^2*‖x‖^2 + 2*ε) • y))) =
      Φ (D₂.χ (recombine two_le_five (κ • x) (Real.sqrt (‖κ • x‖^2 + 2*ε) • y)))
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hκ, mul_pow]
  · rintro ⟨w, hw, rfl⟩
    refine ⟨κ⁻¹ • w.1.val, w.2.val, ?_, w.2.property, ?_⟩
    · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hκ), inv_mul_le_iff₀ hκ, mul_one]; exact hw
    · rw [← hΦ w hw, hχ, smul_smul, mul_inv_cancel₀ hκ.ne', one_smul, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.2 hκ), mul_pow, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hκ.ne', one_pow, one_mul]
end ImageGeneric

section Main
open ActualJointDeepTransport CrossingFreeFace
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {f₀ : P→ℝ} {f₁ : U→ℝ} {u v : ℝ}
  {N : Set (CappedCylinder (U:Set P))}

/-- **The ORIGINAL unconditional L2c-ii: `fullTubeCorrectionTarget` PROVED.** -/
theorem fullTubeCorrectionTarget_holds :
    fullTubeCorrectionTarget (U := U) (g := g) (f₀ := f₀) (f₁ := f₁) (u := u) (v := v) (N := N) := by
  intro A₀ F hends c hc c₃ G p hk2 hdome
  have hχ0 : ∀ m, (indexTwoChart F p hk2).χ m = (F.interior.D p.val).χ m :=
    fun m => toIndexTwo_χ (F.interior.D p.val) hk2 p.property m
  set D₂ := indexTwoChart F p hk2 with hD₂
  have hr := beltNormalRadius_pos D₂
  have hbot : ∀ x : P, g (bottom (U:Set P) x) = f₀ x := fun x =>
    congrFun (ActualIsolatedCriticalValueGap.original_bottom_restriction_eq A₀) x
  have htop : ∀ x : U, g (top (U:Set P) x) = f₁ x := fun x =>
    congrFun (ActualIsolatedCriticalValueGap.original_top_restriction_eq A₀) x
  -- L2/L3: the actual radial suspension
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
  -- the SAME composite as `exists_actual_relative_all_cell_attachment` / c249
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
  -- L2c-i: the outgoing level of the actual free face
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
  -- the band and L4: the same-chart radial band transport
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
  -- CP1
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
  -- the literal image equality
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
    κ, K, J, hκ, hκr, hK, hK1, hJ1, hJ2, hJ3, hJ4⟩
  · intro w
    show collarHomeo B hε hlo hℓs hshi (a (a.symm _)) = _
    rw [Homeomorph.apply_symm_apply]
    exact Subtype.ext (hface w)
  · intro w
    show a.symm ((collarHomeo B hε hlo hℓs hshi).symm _) = _
    congr 1
    exact Subtype.ext (hface' w)
end Main

end Poincare4D.ActualFreeFaceLevelIsotopy

#print axioms Poincare4D.ActualFreeFaceLevelIsotopy.free_image_iff
#print axioms Poincare4D.ActualFreeFaceLevelIsotopy.fullTubeCorrectionTarget_holds
