import CrossingFreeFaceTarget

/-!
# CL-ACTUAL-CROSSING-FREE-FACE: L2c-i for the actual crossing

Proves `crossingFreeFaceTarget` (frozen at `6a11f7c51`). The actual composite is followed explicitly; nothing is
claimed for an arbitrary `e`.

1. **Cut cell.** At zero time, the ORIGINAL cut-cell point is
   `boxCapMap δ (R s) (e s/2) (x, 0)` (`original_parameters_boxCap`). Its positive part is `(R s) • x.2`, of norm
   exactly `R s` on the free face `‖x.2‖ = 1`.
2. **Cap stage** (`comparisonCell_free`). The actual cap comparison is the positive-cone gauge map at time one. Its
   energy is `r² · gauge²` (`forward_one_energy`), and the gauge is `max (‖pos‖/(R s)) √(t/h) = 1` on the free face.
   So the image lies on the ellipsoid boundary `‖pos‖² = r²`, at zero time (`forward_boundary_iff`).
3. **Rounding stage** (`coneRound_free_level`). The actual cone rounding scales `‖pos‖²` by
   `smoothCap(a)/max(r², a-2ε) = smoothCap(a)/r²` (`modelSharpUnionRound_posPart_norm_sq`). The image then satisfies
   `‖pos‖² = smoothCap(a)`. By `endRounded_inner` and `modelAttachedFunction`, the initial family is EXACTLY `0`
   there.
4. **The actual cut comparison** (`actualCut_free_level`). Through `boundedModelInitial_apply` and
   `boundedModelEndPair_cell`, `actualCutHomeomorph` of the free-face point has `endFamily … 0 = 0`.
5. **Native step** (`pasting_free_face_level`). `controlledAllStrataPastingHomeomorph_on_region`, the interior
   region pair, `controlledInteriorLiteralPair_apply`, `nativeInterior_initial_value` and
   `normalizedFamily_on_interiorRegion` combine, with `q.ε = δ = b/4`, to give
   `normalizedFamily A (P (cellMap q), 0) = 0`.
6. **Suspension** (`endpoint_level`). A zero-level point of the initial parameter is forced into the active set.
   The family has zero rate in the band along the SAME flow, so it stays at zero
   (`scalar_zero_of_band_derivative`), and `H (E x, 1) = 0`. `normalizedFamily_one` turns this into
   `g (E x) = c + b/4`.
7. **Producer** (`crossingFreeFaceTarget_holds`). It reruns `exists_actual_joint_upper_transport_fixing_deep` with
   the SAME `η = r(D₂)²`, retaining `S`. It rebuilds `e = P.trans e0` and `a` exactly as
   `exists_actual_relative_all_cell_attachment` does, restates all of their laws, and adds the free-face level.

`cutFreeFace` (the belt region `‖q.2‖ = 1`, rim and corners included) is therefore the correct specification for the
actual map; no counterexample arises. The normal-coordinate correction L2c-ii is NOT proved here.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 400000
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.CrossingFreeFace
open ProperCobordism NativeComparisonTransport NativeSuspensionFlow NativeJointSuspension
open DifferentialGeometry.Topology.Morse DifferentialGeometry.Analysis.ODE

section Level
variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
variable {U : Opens P} {H : CappedCylinder (U:Set P) × ℝ → ℝ} {ε : ℝ}

/-- Level law of the actual suspension endpoint: the zero level of the initial parameter goes to the zero level of
the final parameter. A zero-level point is forced into the active set, and `H` has zero rate along the flow in the
band, so it stays zero (`scalar_zero_of_band_derivative`). -/
theorem endpoint_level (S : GeneralComparisonSuspension U H ε) (x : CappedCylinder (U:Set P))
    (hx : H (x, 0) = 0) : H (S.endpointHomeomorph x, 1) = 0 := by
  let F := S.dynamics
  have hL : 0 < 2*ε := mul_pos (by norm_num) S.positive
  have hband : |H (x, 0)| ≤ 2*ε := by rw [hx, abs_zero]; exact hL.le
  have hχ := S.χ_one (x, 0) hband ⟨le_rfl, zero_le_one⟩
  have hmem : (x, (0:ℝ)) ∈ tsupport S.χ :=
    subset_closure (by rw [mem_support, hχ]; exact one_ne_zero)
  have hxA : x ∈ S.active := by
    rw [S.active_eq]
    exact ⟨(x, 0), hmem, rfl⟩
  have hd (u : ℝ) := hasDerivAt_df_comp_integralCurve H S.H_smooth S.Z (F.solves (x, 0)) u
  have hz : ∀ u ∈ Icc (0:ℝ) 1, |H (F.flow (x, 0) u)| ≤ 2*ε →
      deriv (fun t => H (F.flow (x, 0) t)) u = 0 := by
    intro u hu hb
    change deriv (H ∘ F.flow (x, 0)) u = 0
    rw [(hd u).deriv]
    exact S.level_rate_zero _ hb (F.time_forward_bounds x hu)
  have h0 : H (F.flow (x, 0) 0) = 0 := by rw [F.initial]; exact hx
  have h1 := scalar_zero_of_band_derivative (f := fun t => H (F.flow (x, 0) t))
    (fun u => (hd u).differentiableAt) hL hz ⟨le_rfl, zero_le_one⟩ h0 1 ⟨zero_le_one, le_rfl⟩
  have hflow : F.flow (x, 0) 1 = (F.forward x, 1) := Prod.ext rfl (F.time_forward x hxA (by norm_num))
  rw [GeneralComparisonSuspension.endpointHomeomorph_point]
  change H (F.forward x, 1) = 0
  rw [← hflow]
  exact h1
end Level


section Model
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Handle
open DifferentialGeometry.Topology.Morse.CellAttachment
open EndLocalRounding EndRoundingSameCut CommonEndCutProducer PositiveConeGauge
variable {n k : ℕ} (hk : k ≤ n)

/-- Model stage 2: on the boundary `‖pos‖² = r²` of the half ellipsoid, at zero inward time, the actual cone
rounding lands EXACTLY on the zero level of the rounded initial family. -/
theorem coneRound_free_level (c ε r δ R₀ R₁ : ℝ) (hε : 0 ≤ ε) (hδ : 0 < δ) (hδr : δ < r^2) (hRR : R₀ < R₁)
    (hR₀ : 0 ≤ R₀) (hbig : 2*(r^2+2*ε+δ) ≤ R₀^2) (y : MorseModel n × ℝ)
    (hy : y ∈ halfEllipsoid hk ε r) (ht : y.2 = 0) (hp : ‖posPart hk y.1‖^2 = r^2) :
    endFamily hk c ε r δ R₀ R₁ 0 (coneRound hk ε r δ y) = 0 := by
  have hr2 : 0 < r^2 := lt_trans hδ hδr
  have ha : ‖negPart hk y.1‖^2 ≤ 2*ε + r^2 := by
    have := hy.2.2; rw [ht, hp] at this; linarith
  have hB : modelSharpUnionBound ε r (‖negPart hk y.1‖^2) = r^2 := by
    unfold modelSharpUnionBound; exact max_eq_left (by linarith)
  have hpos : ‖posPart hk (modelSharpUnionRound hk ε r δ y.1)‖^2 = smoothCap ε r δ (‖negPart hk y.1‖^2) := by
    rw [modelSharpUnionRound_posPart_norm_sq hk ε r δ hδ hδr, hB, hp, div_mul_cancel₀ _ hr2.ne']
  have hneg : negPart hk (modelSharpUnionRound hk ε r δ y.1) = negPart hk y.1 :=
    modelSharpUnionRound_negPart hk ε r δ y.1
  have hC : smoothCap ε r δ (‖negPart hk y.1‖^2) ≤ r^2 :=
    smoothCap_le_max_sub.trans (max_le le_rfl (by linarith))
  have hround : coneRound hk ε r δ y = (modelSharpUnionRound hk ε r δ y.1, 0) := by
    unfold coneRound; rw [ht, mul_zero]
  have hnorm : morseNorm n (modelSharpUnionRound hk ε r δ y.1)^2 + 2*(0:ℝ) ≤ R₀^2 := by
    rw [morseNorm_sq_eq_negPart_add_posPart hk, hneg, hpos]
    linarith
  have hatt : modelAttachedFunction hk c ε r δ (modelSharpUnionRound hk ε r δ y.1) = c := by
    have hpos' : ‖posPart hk (modelSharpUnionRound hk ε r δ y.1)‖ ^ (2:ℕ) =
        smoothCap ε r δ (‖negPart hk (modelSharpUnionRound hk ε r δ y.1)‖ ^ (2:ℕ)) := by
      rw [hneg]; exact hpos
    simp only [modelAttachedFunction, hpos', sub_self, mul_zero, add_zero]
  have hrd : endRounded hk c ε r δ R₀ R₁ (modelSharpUnionRound hk ε r δ y.1, 0) = c := by
    rw [endRounded_inner hk c ε r δ R₀ R₁ hRR hR₀ (modelSharpUnionRound hk ε r δ y.1, 0) hnorm]
    simp only [hatt, add_zero]
  rw [hround]
  show (1 - 0) * (endRounded hk c ε r δ R₀ R₁ (modelSharpUnionRound hk ε r δ y.1, 0) - c) +
    0 * (morseNormalForm hk c (modelSharpUnionRound hk ε r δ y.1) + 0 - c - ε) = 0
  rw [hrd]
  ring

/-- Model stage 1: the actual rectangular-cap comparison sends a free-face cap point (`‖pos‖ = R`, zero time) to
the ellipsoid boundary `‖pos‖² = r²`, at zero time. -/
theorem comparisonCell_free (ε R h r : ℝ) (hε : 0 < ε) (hR : 0 < R) (hh : 0 < h) (hr : 0 < r)
    (z : OriginalCap hk ε R h) (hpos : ‖posPart hk z.1.1‖ = R) (ht : z.1.2 = 0) :
    (comparisonCell hk ε R h r hε hR hh hr z).2 = 0 ∧
      ‖posPart hk (comparisonCell hk ε R h r hε hR hh hr z).1‖^2 = r^2 ∧
      comparisonCell hk ε R h r hε hR hh hr z ∈ halfEllipsoid hk ε r := by
  let Z0 : filledCap hk ε := ⟨z.1, ⟨z.2.1, z.2.2.2.2⟩⟩
  let j := gaugeHomeomorph (m := n-k) R h r hR hh hr 1
  have hc : comparisonCell hk ε R h r hε hR hh hr z = (capTransport hk ε hε j Z0).1 := rfl
  have hcp := capTransport_positive hk ε hε j Z0
  let W : PositiveCoordinates (n-k) := capPositive hk ε Z0
  have hW1 : ‖W.1‖ = R := hpos
  have hW2 : W.2 = 0 := NNReal.eq ht
  have hgauge : PositiveConeGauge.gauge R h W = 1 := by
    unfold PositiveConeGauge.gauge
    rw [hW1, div_self hR.ne', hW2]
    simp
  have henergy : energy (forward R h r 1 W) = r^2 := by
    rw [forward_one_energy, hgauge]; ring
  have htime : (forward R h r 1 W).2 = 0 := (forward_boundary_iff R h r hR hh hr 1 W).2 hW2
  have hjW : j W = forward R h r 1 W := rfl
  have hcp1 : (capPositive hk ε (capTransport hk ε hε j Z0)).1 = (j W).1 := congrArg Prod.fst hcp
  have hcp2 : ((capPositive hk ε (capTransport hk ε hε j Z0)).2 : ℝ) = ((j W).2 : ℝ) :=
    congrArg (fun w : PositiveCoordinates (n-k) => (w.2 : ℝ)) hcp
  have hpos' : posPart hk (comparisonCell hk ε R h r hε hR hh hr z).1 = (j W).1 := by
    rw [hc]; exact hcp1
  have ht' : (comparisonCell hk ε R h r hε hR hh hr z).2 = ((j W).2 : ℝ) := by
    rw [hc]; exact hcp2
  refine ⟨?_, ?_, (actualRectangularCapHomeomorph hk ε R h r hε hR hh hr z).2⟩
  · rw [ht', hjW, htime]; rfl
  · rw [hpos', hjW]
    have : energy (forward R h r 1 W) = ‖(forward R h r 1 W).1‖^2 + 2*((forward R h r 1 W).2 : ℝ) := rfl
    rw [this, htime] at henergy
    simpa using henergy

end Model


section CutValue
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Handle
open DifferentialGeometry.Topology.Morse.CellAttachment DifferentialGeometry.Topology.Morse.ManifoldCellAttachment
open EndLocalRounding EndRoundingSameCut CommonEndCutProducer ActualBoundedEndPair BoundedModelEndPair
open NativeCriticalAttachment ActualCompactCollarScaleContract
variable {n k : ℕ} (hk : k ≤ n) (c : ℝ)
variable {center η : ℝ} {H X : Type*} [TopologicalSpace H] [TopologicalSpace X] [ChartedSpace H X]
variable {I : ModelWithCorners ℝ (MorseModel n) H} {f : X → ℝ}
variable {chart : MorseChart n k hk center I f}
variable (d : CutData) (hR : 0 < d.R) (q : RoundingData chart η)
variable (S : CollarScaleData q.ε q.r q.R₂ (sourceEnergy d)) (heq : d.δ = q.ε)

include heq in
/-- The actual cut comparison sends every free-face point (`‖x.2‖ = 1`, zero time) of the ORIGINAL cut cell onto
the zero level of the actual rounded initial family. -/
theorem actualCut_free_level (x : StandardHandle k (n-k))
    (hx : ‖(x.2 : EuclideanSpace ℝ (Fin (n-k)))‖ = 1)
    (hmem : boxCapMap hk d.δ (d.R*d.s) (d.e*d.s/2) (x, 0) ∈ cutSource hk c d) :
    endFamily hk c q.ε q.r q.δ q.R₀ q.R₁ 0 (actualCutHomeomorph hk c d hR q S heq ⟨_, hmem⟩).val = 0 := by
  let C := actualConfig hk d hR q S
  have hr0 : C.r₀ = d.R*d.s := rfl
  have hh0 : C.h = d.e*d.s/2 := rfl
  have hr1 : C.r₁ = q.r := rfl
  have hcap : boxCapMap hk d.δ (d.R*d.s) (d.e*d.s/2) (x, 0) ∈ rectangularCap hk d.δ C.r₀ C.h :=
    boxCapMap_mem hk d.δ (d.R*d.s) (d.e*d.s/2) d.δ_pos.le C.r₀_pos.le C.h_pos.le (x, 0)
  let z : OriginalCap hk d.δ C.r₀ C.h := ⟨_, hcap⟩
  have hbig' : 2*(C.r₁^2+2*d.δ+q.δ) ≤ q.R₀^2 := by rw [hr1, heq]; exact q.big
  have hδr' : q.δ < C.r₁^2 := by rw [hr1]; exact q.δ_lt
  have h1a : (actualCutHomeomorph hk c d hR q S heq ⟨_, hmem⟩).val =
      (boundedModelInitialHomeomorph hk c d.δ d.δ_pos C S.depth S.depth_pos q.δ q.R₀ q.R₁ q.δ_pos
        hδr' q.R₀_R₁ q.R₀_nonneg hbig' ⟨z.1, Or.inr z.2⟩).val := by
    change (boundedModelInitialHomeomorph hk c d.δ d.δ_pos C S.depth S.depth_pos q.δ q.R₀ q.R₁ q.δ_pos
      hδr' q.R₀_R₁ q.R₀_nonneg hbig' ⟨z.1, _⟩).val = _
    rfl
  have h1 : (actualCutHomeomorph hk c d hR q S heq ⟨_, hmem⟩).val =
      coneRound hk d.δ C.r₁ q.δ (boundedModelEndPairHomeomorph hk c d.δ d.δ_pos C S.depth S.depth_pos
        ⟨z.1, Or.inr z.2⟩).val := by
    exact h1a.trans (boundedModelInitial_apply hk c d.δ d.δ_pos C S.depth S.depth_pos q.δ q.R₀ q.R₁ q.δ_pos
      hδr' q.R₀_R₁ q.R₀_nonneg hbig' _)
  have hcell := boundedModelEndPair_cell hk c d.δ d.δ_pos C S.depth S.depth_pos z
  have hval : (actualCutHomeomorph hk c d hR q S heq ⟨_, hmem⟩).val =
      coneRound hk d.δ C.r₁ q.δ (comparisonCell hk d.δ C.r₀ C.h C.r₁ d.δ_pos C.r₀_pos C.h_pos C.r₁_pos z) :=
    by rw [h1, hcell]
  have hpos : ‖posPart hk z.1.1‖ = C.r₀ := by
    show ‖posPart hk (boxCapMap hk d.δ (d.R*d.s) (d.e*d.s/2) (x, 0)).1‖ = _
    rw [boxCapMap_pos, norm_smul, Real.norm_eq_abs, abs_of_pos (mul_pos hR d.s_pos)]
    show d.R*d.s*‖(x.2 : EuclideanSpace ℝ (Fin (n-k)))‖ = _
    rw [hx, mul_one, hr0]
  have ht : z.1.2 = 0 := by
    show (boxCapMap hk d.δ (d.R*d.s) (d.e*d.s/2) (x, 0)).2 = 0
    simp [boxCapMap]
  obtain ⟨ht', hp', hy'⟩ :=
    comparisonCell_free hk d.δ C.r₀ C.h C.r₁ d.δ_pos C.r₀_pos C.h_pos C.r₁_pos z hpos ht
  rw [hval, ← heq]
  exact coneRound_free_level hk c d.δ C.r₁ q.δ q.R₀ q.R₁ d.δ_pos.le q.δ_pos hδr' q.R₀_R₁ q.R₀_nonneg
    hbig' _ hy' ht' hp'
end CutValue


section Native
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Handle
open DifferentialGeometry.Topology.Morse.CellAttachment DifferentialGeometry.Topology.Morse.ManifoldCellAttachment
open EndLocalRounding EndRoundingSameCut CommonEndCutProducer ActualBoundedEndPair
open ProperJointHandles AllStrataCommonCut ActualJointRoundingContract ActualJointGlobalRegularFamily
open ControlledAllStrataAttachment ActualNativeInteriorPair ActualAllStrataPairPasting ControlledDeepPairScale
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {f₀ : P→ℝ} {f₁ : U→ℝ} {u v c η : ℝ}
  {N : Set (CappedCylinder (U:Set P))} {F : JointFamily U g f₀ f₁ u v N}
variable (A : JointRoundings F c η)

theorem regionPair_inl_val (p : InteriorAt (g:=g) (u:=u) (v:=v) c)
    (y : (allAttachmentSource A ∩ allRegion A (.inl p) : Set (CappedCylinder (U:Set P))))
    (hy : y.val ∈ ((nativeInteriorRegion A p ∩ {x | g x ≤ c - A.b/4}) ∪ range (A.cut.cellMap (.inl p)) :
      Set (CappedCylinder (U:Set P)))) :
    (controlledAllRegionPair A (.inl p) y).val = (controlledInteriorLiteralPairHomeomorph A p ⟨y.val, hy⟩).val :=
  rfl

/-- The actual `P` sends every interior cut free-face point onto the actual rounded initial level. -/
theorem pasting_free_face_level (p : InteriorAt (g:=g) (u:=u) (v:=v) c)
    (q : cellSpace F c (.inl p)) (hq : q ∈ RelativeMarkedTrace.cutFreeFace F c p) :
    normalizedFamily A ((controlledAllStrataPastingHomeomorph A
      ⟨A.cut.allCellMap ⟨.inl p, q⟩, Or.inr ⟨⟨.inl p, q⟩, rfl⟩⟩).val, 0) = 0 := by
  have hx : A.cut.allCellMap ⟨.inl p, q⟩ ∈ allRegion A (.inl p) := allCell_subset_region A (.inl p) ⟨q, rfl⟩
  rw [controlledAllStrataPastingHomeomorph_on_region A (.inl p) _ hx]
  let z := interiorCellPhysical A p q
  have hsrc : nativeInteriorSourceMap A p z = A.cut.allCellMap ⟨.inl p, q⟩ := nativeInteriorSource_original_cell A p q
  have hy : A.cut.allCellMap ⟨.inl p, q⟩ ∈ ((nativeInteriorRegion A p ∩ {x | g x ≤ c - A.b/4}) ∪
      range (A.cut.cellMap (.inl p)) : Set (CappedCylinder (U:Set P))) := Or.inr ⟨q, rfl⟩
  rw [regionPair_inl_val A p _ hy]
  have he : (⟨A.cut.allCellMap ⟨.inl p, q⟩, hy⟩ : ((nativeInteriorRegion A p ∩ {x | g x ≤ c - A.b/4}) ∪
      range (A.cut.cellMap (.inl p)) : Set (CappedCylinder (U:Set P)))) =
      ⟨nativeInteriorSourceMap A p z, (Set.ext_iff.mp (nativeInteriorSource_range_eq A p) _).mp ⟨z, rfl⟩⟩ :=
    Subtype.ext hsrc.symm
  rw [he, controlledInteriorLiteralPair_apply]
  let w := controlledInteriorFaceHomeomorph A p z
  have htgt : nativeInteriorTargetMap A p w = nativeInteriorPoint A p (interiorTargetCoordinate A p w) := rfl
  rw [htgt, normalizedFamily_on_interiorRegion A p _ ⟨_, rfl⟩]
  have hinit := nativeInterior_initial_value A p (interiorTargetCoordinate A p w)
  rw [← endFamily_boundary] at hinit
  -- the model point of `w` is the actual cut comparison of the cut free-face point
  have hw2 : (w.1.1 : DifferentialGeometry.Topology.Morse.MorseModel 5 × ℝ).2 = 0 := w.2
  have hcoord : ((interiorTargetCoordinate A p w).1, (0:ℝ)) = (w.1.1 : DifferentialGeometry.Topology.Morse.MorseModel 5 × ℝ) :=
    Prod.ext rfl hw2.symm
  have hmem : boxCapMap (F.interior.hk p.val) (interiorCut A p).δ ((interiorCut A p).R*(interiorCut A p).s)
      ((interiorCut A p).e*(interiorCut A p).s/2) (q, 0) ∈ cutSource (F.interior.hk p.val) c (interiorCut A p) := by
    rw [← original_parameters_boxCap]
    exact Or.inr ⟨(q, 0), rfl⟩
  have hz : z.1.1 = ⟨_, hmem⟩ := Subtype.ext (original_parameters_boxCap (F.interior.hk p.val) (interiorCut A p) (q, 0))
  have hwval : (w.1.1 : DifferentialGeometry.Topology.Morse.MorseModel 5 × ℝ) =
      (actualCutHomeomorph (F.interior.hk p.val) c (interiorCut A p) (interiorCut_radius_pos A p) (A.qI p)
        ((controlledCompactCollarScales A).interior p) (interiorCut_epsilon A p) ⟨_, hmem⟩).val := by
    show (actualCutHomeomorph (F.interior.hk p.val) c (interiorCut A p) (interiorCut_radius_pos A p) (A.qI p)
        ((controlledCompactCollarScales A).interior p) (interiorCut_epsilon A p) z.1.1).val = _
    rw [hz]
  have hzero := actualCut_free_level (F.interior.hk p.val) c (interiorCut A p) (interiorCut_radius_pos A p) (A.qI p)
    ((controlledCompactCollarScales A).interior p) (interiorCut_epsilon A p) q hq hmem
  rw [hcoord, hwval, hzero] at hinit
  have hε : (A.qI p).ε = A.b/4 := (interiorCut_epsilon A p).symm.trans ((A.cut.δ_eq _).trans A.cut_eq)
  linarith
end Native


section Assembly
open ProperJointHandles AllStrataCommonCut ActualJointRoundingContract HCAllStrataCriticalValueContract
open ControlledAllStrataAttachment ActualJointGlobalRegularFamily ActualJointDeepTransport
open ProperMorseHandleAttachment ProperMorseHandleCharts DifferentialGeometry.Topology.Morse.ManifoldCellAttachment
open ActualSmoothMorseNormalProducts CountableMorseSupplier RelativeMarkedTrace
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {f₀ : P→ℝ} {f₁ : U→ℝ} {u v : ℝ}
  {N : Set (CappedCylinder (U:Set P))}

/-- **L2c-i for the actual crossing.** -/
theorem crossingFreeFaceTarget_holds :
    crossingFreeFaceTarget (U := U) (g := g) (f₀ := f₀) (f₁ := f₁) (u := u) (v := v) (N := N) := by
  intro A₀ F hends c hc c' D₂
  have hr := ActualMorseLevelSpheres.beltNormalRadius_pos D₂
  have hbot : ∀ x : P, g (bottom (U:Set P) x) = f₀ x := fun x =>
    congrFun (ActualIsolatedCriticalValueGap.original_bottom_restriction_eq A₀) x
  have htop : ∀ x : U, g (top (U:Set P) x) = f₁ x := fun x =>
    congrFun (ActualIsolatedCriticalValueGap.original_top_restriction_eq A₀) x
  obtain ⟨ρ, hρ, hρη, A, S, E, hES, hdeep, -, -, -, e0, he0, -, he0ends, he0iends⟩ :=
    exists_actual_joint_upper_transport_fixing_deep F hends c hc ((handleRadius D₂)^2) (by positivity)
      A₀.smooth A₀.sublevels hbot htop
  -- the SAME composite as `exists_actual_relative_all_cell_attachment`
  let e : (A.cut.lowerSet ∪ range A.cut.allCellMap : Set (CappedCylinder (U:Set P))) ≃ₜ
      ({x : CappedCylinder (U:Set P) | g x ≤ c+A.b/4} : Set _) :=
    (controlledAllStrataPastingHomeomorph A).trans e0
  have hevalue (x) : (e x).val = E (controlledAllStrataPastingHomeomorph A x).val :=
    he0 (controlledAllStrataPastingHomeomorph A x)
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
  have heends (x) := And.intro
    ((he0ends (controlledAllStrataPastingHomeomorph A x)).1.trans
      (controlledAllStrataPastingHomeomorph_ends_iff A x).1)
    ((he0ends (controlledAllStrataPastingHomeomorph A x)).2.trans
      (controlledAllStrataPastingHomeomorph_ends_iff A x).2)
  have heiends (y) := And.intro
    ((controlledAllStrataPastingHomeomorph_symm_ends_iff A (e0.symm y)).1.trans (he0iends y).1)
    ((controlledAllStrataPastingHomeomorph_symm_ends_iff A (e0.symm y)).2.trans (he0iends y).2)
  let a := (A.cut.unionHomeomorph A₀.smooth.continuous).trans e
  have halower (x : A.cut.lowerSet) :
      (a (A.cut.lowerCopy x)).val = (e ⟨x.val, Or.inl x.property⟩).val :=
    congrArg (fun z => (e z).val) (Subtype.ext (A.cut.unionHomeomorph_lower A₀.smooth.continuous x))
  have hacell (q : A.cut.cells) : (a (A.cut.cellCopy q)).val = (e ⟨A.cut.allCellMap q, Or.inr ⟨q, rfl⟩⟩).val :=
    congrArg (fun z => (e z).val) (Subtype.ext (A.cut.unionHomeomorph_cell A₀.smooth.continuous q))
  -- the actual outgoing level of the whole cut free face
  have hPlevel := fun (p : InteriorAt (g:=g) (u:=u) (v:=v) c) (q : cellSpace F c (.inl p))
      (hq : q ∈ cutFreeFace F c p) => pasting_free_face_level A p q hq
  have hlevel : ∀ p : InteriorAt (g:=g) (u:=u) (v:=v) c, CrossingFreeFaceLevel F c ρ A e p := by
    intro p q hq
    have h1 := endpoint_level S _ (hPlevel p q hq)
    let x : (A.cut.lowerSet ∪ range A.cut.allCellMap : Set (CappedCylinder (U:Set P))) :=
      ⟨A.cut.allCellMap ⟨.inl p, q⟩, Or.inr ⟨⟨.inl p, q⟩, rfl⟩⟩
    have h2 := normalizedFamily_one A (S.endpointHomeomorph (controlledAllStrataPastingHomeomorph A x).val)
    have h3 : (e x).val = S.endpointHomeomorph (controlledAllStrataPastingHomeomorph A x).val :=
      (hevalue x).trans (congrArg (fun G : CappedCylinder (U:Set P) ≃ₜ CappedCylinder (U:Set P) =>
        G (controlledAllStrataPastingHomeomorph A x).val) hES)
    have h4 : g (e x).val = g (S.endpointHomeomorph (controlledAllStrataPastingHomeomorph A x).val) :=
      congrArg g h3
    have h1' : normalizedFamily A (S.endpointHomeomorph (controlledAllStrataPastingHomeomorph A x).val, 1) = 0 := h1
    show g (e x).val = c + A.b/4
    linarith
  refine ⟨ρ, A, S, E, e, a, hρ, hρη, hES, hevalue, hefix, heifix, heends, heiends, hdeep, fun _ => rfl,
    halower, ?_, hacell, hPlevel, hlevel, ?_⟩
  · intro x hx
    rw [halower]
    exact hefix ⟨x.val, Or.inl x.property⟩ hx
  · intro p q hq
    rw [hacell]
    exact hlevel p q hq
end Assembly

end Poincare4D.CrossingFreeFace

#print axioms Poincare4D.CrossingFreeFace.endpoint_level
#print axioms Poincare4D.CrossingFreeFace.crossingFreeFaceTarget_holds
