import TubeCorrectionTarget
import RelativeMarkedTrace
import SingleCrossingTrace

/-!
# CL-ACTUAL-FREE-FACE-TUBE-CORRECTION: proof

Proves `tubeCorrectionTarget` (frozen at `c6fe32ba7`, `TARGET_FREEZE.sha256` `17c301cb…`) for the ACTUAL index-two
critical point `p` (`k(p) = 2`, `D₂ = indexTwoChart F p hk2`, literally `F.interior.D p`).

**CP1, actual normal coordinates.** The actual chain of c249 is followed POINTWISE, not just to the level.
1. The original cut cell gives `boxCapMap δ (R s) (e s/2) (x, 0)`.
2. The cap gauge at time one (`comparisonCell_free_point`) gives `(recombine (√(2ε+r²) • x.1) (r • x.2), 0)`.
   - The inverse cap radius cancels `√(2ε+R²)`.
   - The factor is `alpha = r·gauge/√energy = r/R`.
3. The cone rounding (`coneRound_free_point`) gives `recombine (√(2ε+r²) • x.1) (√(smoothCap((2ε+r²)‖x.1‖²)) • x.2)`,
   i.e. `freeFaceModel`, because the sharp bound is `max(r², ·) = r²`.
4. The actual cut comparison and the native interior step (`actualCut_free_point`, `pasting_free_face_point`) show
   that `P` is EXACTLY `χ ∘ freeFaceModel`, with the model point in the chart ball.

Then `e = E ∘ P`, `H = ψ ∘ a` with `ψ = flow (ℓ - s)` on the level `ℓ` give the explicit `H` formula. The inverse
normal coordinates use `smoothCap > 0` (`smoothCap_pos`). Injectivity of `χ` on the chart ball, of `E` and of the
flow make the free face a CLOSED EMBEDDED `D² × S²` in the level `s`.

**CP2, relative collar correction.** `collarCorrection` is glued (`continuous_if_le`) from the identity on
`g ≤ L = ℓ - ε` and the collar step `y ↦ flow (K λ(g y) (faceProjection y)) (s - g y)` on `L ≤ g ≤ s`. It uses the
SAME `B` flow and an arbitrary level isotopy `K`, with inverse `(K λ).symm`. `conditionalCorrection_holds` then
carries the actual free face exactly onto a closed dome sub-tube whenever `K 1` does so on the level.

The level isotopy itself (`LevelTubeIsotopy` of the actual free-face image onto a dome sub-tube) is the exact OPEN
leaf. `fullTubeCorrectionTarget` is NOT claimed.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 400000
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.ActualTubeCorrection

section Chain
open ProperCobordism NativeComparisonTransport NativeSuspensionFlow NativeJointSuspension
open DifferentialGeometry.Topology.Morse DifferentialGeometry.Analysis.ODE

section Model
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Handle
open DifferentialGeometry.Topology.Morse.CellAttachment
open EndLocalRounding EndRoundingSameCut CommonEndCutProducer PositiveConeGauge
variable {n k : ℕ} (hk : k ≤ n)

/-- Model stage 1, the actual point: the rectangular-cap comparison sends the free-face cap point of `x`
(`‖x.2‖ = 1`, zero time) to `(recombine (√(2ε+r²) • x.1) (r • x.2), 0)`. -/
theorem comparisonCell_free_point (ε R h r : ℝ) (hε : 0 < ε) (hR : 0 < R) (hh : 0 < h) (hr : 0 < r)
    (x : StandardHandle k (n-k)) (hx : ‖(x.2 : EuclideanSpace ℝ (Fin (n-k)))‖ = 1)
    (z : OriginalCap hk ε R h) (hz : z.1 = boxCapMap hk ε R h (x, 0)) :
    comparisonCell hk ε R h r hε hR hh hr z =
      (recombine hk (Real.sqrt (2*ε+r^2) • (x.1 : EuclideanSpace ℝ (Fin k)))
        (r • (x.2 : EuclideanSpace ℝ (Fin (n-k)))), 0) := by
  let Z0 : filledCap hk ε := ⟨z.1, ⟨z.2.1, z.2.2.2.2⟩⟩
  let j := gaugeHomeomorph (m := n-k) R h r hR hh hr 1
  let W : PositiveCoordinates (n-k) := capPositive hk ε Z0
  have hW1 : W.1 = R • (x.2 : EuclideanSpace ℝ (Fin (n-k))) := by
    show posPart hk z.1.1 = _
    rw [hz, boxCapMap_pos]
  have hW2 : (W.2 : ℝ) = 0 := by
    show z.1.2 = 0
    rw [hz]; simp [boxCapMap]
  have hneg : negPart hk z.1.1 = Real.sqrt (2*ε+R^2) • (x.1 : EuclideanSpace ℝ (Fin k)) := by
    rw [hz]
    show negPart hk (recombine hk _ _) = _
    rw [negPart_recombine]
    simp [norm_smul, hx, abs_of_pos hR]
  have hnR : ‖W.1‖ = R := by rw [hW1, norm_smul, hx, Real.norm_eq_abs, abs_of_pos hR, mul_one]
  have hgauge : PositiveConeGauge.gauge R h W = 1 := by
    unfold PositiveConeGauge.gauge
    rw [hnR, div_self hR.ne', hW2]
    simp
  have henergy : energy W = R^2 := by
    show ‖W.1‖^2 + 2*(W.2 : ℝ) = _
    rw [hnR, hW2, mul_zero, add_zero]
  have hW0 : W ≠ 0 := by
    intro h0
    have : ‖W.1‖ = 0 := by rw [h0]; simp
    rw [hnR] at this; exact hR.ne' this
  have halpha : alpha R h r W = r / R := by
    unfold alpha
    rw [ite_eq_right hW0, hgauge, henergy, Real.sqrt_sq hR.le, mul_one]
  have hfac : PositiveConeGauge.factor R h r 1 W = r / R := by
    unfold PositiveConeGauge.factor
    rw [halpha]; simp
  have hjW : j W = forward R h r 1 W := rfl
  have hj1 : (j W).1 = r • (x.2 : EuclideanSpace ℝ (Fin (n-k))) := by
    rw [hjW]
    show PositiveConeGauge.factor R h r 1 W • W.1 = _
    rw [hfac, hW1, smul_smul, div_mul_cancel₀ _ hR.ne']
  have hj2 : ((j W).2 : ℝ) = 0 := by
    rw [hjW]
    show PositiveConeGauge.factor R h r 1 W ^ 2 * (W.2 : ℝ) = 0
    rw [hW2, mul_zero]
  have hcapW : capRadius ε W = Real.sqrt (2*ε+R^2) := by
    unfold capRadius; rw [hnR, hW2, mul_zero, add_zero]
  have hcapj : capRadius ε (j W) = Real.sqrt (2*ε+r^2) := by
    unfold capRadius
    rw [hj1, hj2, norm_smul, hx, Real.norm_eq_abs, abs_of_pos hr, mul_one, mul_zero, add_zero]
  have hsq : Real.sqrt (2*ε+R^2) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
  have hc : comparisonCell hk ε R h r hε hR hh hr z =
      (recombine hk (capRadius ε (j W) • ((capRadius ε W)⁻¹ • negPart hk z.1.1)) (j W).1, ((j W).2 : ℝ)) :=
    rfl
  rw [hc, hj1, hj2, hcapj, hcapW, hneg, smul_smul, smul_smul, mul_assoc, inv_mul_cancel₀ hsq, mul_one]

/-- Model stage 2, the actual point: the cone rounding of the free-face ellipsoid point. -/
theorem coneRound_free_point (ε r δ : ℝ) (hε : 0 ≤ ε) (hr : 0 < r)
    (a : EuclideanSpace ℝ (Fin k)) (ha : ‖a‖ ≤ 1) (b : EuclideanSpace ℝ (Fin (n-k))) :
    coneRound hk ε r δ (recombine hk (Real.sqrt (2*ε+r^2) • a) (r • b), 0) =
      (recombine hk (Real.sqrt (2*ε+r^2) • a)
        (Real.sqrt (smoothCap ε r δ ((2*ε+r^2)*‖a‖^2)) • b), 0) := by
  have hround : coneRound hk ε r δ (recombine hk (Real.sqrt (2*ε+r^2) • a) (r • b), 0) =
      (modelSharpUnionRound hk ε r δ (recombine hk (Real.sqrt (2*ε+r^2) • a) (r • b)), 0) := by
    unfold coneRound; rw [mul_zero]
  have hn : ‖Real.sqrt (2*ε+r^2) • a‖^2 = (2*ε+r^2)*‖a‖^2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), mul_pow,
      Real.sq_sqrt (by positivity)]
  have hB : modelSharpUnionBound ε r ((2*ε+r^2)*‖a‖^2) = r^2 := by
    unfold modelSharpUnionBound
    have : ‖a‖^2 ≤ 1 := by nlinarith [norm_nonneg a]
    exact max_eq_left (by nlinarith)
  rw [hround]
  unfold modelSharpUnionRound
  rw [negPart_recombine, posPart_recombine, hn, hB, smul_smul,
    Real.sqrt_div' _ (sq_nonneg r), Real.sqrt_sq hr.le, div_mul_cancel₀ _ hr.ne']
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
/-- The actual cut comparison of a free-face point (`‖x.2‖ = 1`, zero time) of the ORIGINAL cut cell is the explicit
model point `(recombine (√(2ε+r²) • x.1) (√(smoothCap((2ε+r²)‖x.1‖²)) • x.2), 0)` of the rounding data. -/
theorem actualCut_free_point (x : StandardHandle k (n-k))
    (hx : ‖(x.2 : EuclideanSpace ℝ (Fin (n-k)))‖ = 1)
    (hmem : boxCapMap hk d.δ (d.R*d.s) (d.e*d.s/2) (x, 0) ∈ cutSource hk c d) :
    (actualCutHomeomorph hk c d hR q S heq ⟨_, hmem⟩).val =
      (recombine hk (Real.sqrt (2*q.ε+q.r^2) • (x.1 : EuclideanSpace ℝ (Fin k)))
        (Real.sqrt (smoothCap q.ε q.r q.δ ((2*q.ε+q.r^2)*‖(x.1 : EuclideanSpace ℝ (Fin k))‖^2)) •
          (x.2 : EuclideanSpace ℝ (Fin (n-k)))), 0) := by
  let C := actualConfig hk d hR q S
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
  have hpt := comparisonCell_free_point hk d.δ C.r₀ C.h C.r₁ d.δ_pos C.r₀_pos C.h_pos C.r₁_pos x hx z rfl
  have hx1 : ‖(x.1 : EuclideanSpace ℝ (Fin k))‖ ≤ 1 := x.1.2
  rw [hval, hpt, coneRound_free_point hk d.δ C.r₁ q.δ d.δ_pos.le C.r₁_pos _ hx1, hr1, heq]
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

/-- CP1, the actual point: `P` sends every interior cut free-face point `q` to `χ (freeFaceModel A p q)`, in the
chart `χ` of `A.DI p`, and the model point lies in the chart ball `interiorBall A p`. -/
theorem pasting_free_face_point (p : InteriorAt (g:=g) (u:=u) (v:=v) c)
    (q : cellSpace F c (.inl p)) (hq : q ∈ RelativeMarkedTrace.cutFreeFace F c p) :
    freeFaceModel A p q ∈ interiorBall A p ∧
    (controlledAllStrataPastingHomeomorph A
      ⟨A.cut.allCellMap ⟨.inl p, q⟩, Or.inr ⟨⟨.inl p, q⟩, rfl⟩⟩).val = (A.DI p).χ (freeFaceModel A p q) := by
  have hx : A.cut.allCellMap ⟨.inl p, q⟩ ∈ allRegion A (.inl p) := allCell_subset_region A (.inl p) ⟨q, rfl⟩
  let z := interiorCellPhysical A p q
  have hsrc : nativeInteriorSourceMap A p z = A.cut.allCellMap ⟨.inl p, q⟩ := nativeInteriorSource_original_cell A p q
  have hy : A.cut.allCellMap ⟨.inl p, q⟩ ∈ ((nativeInteriorRegion A p ∩ {x | g x ≤ c - A.b/4}) ∪
      range (A.cut.cellMap (.inl p)) : Set (CappedCylinder (U:Set P))) := Or.inr ⟨q, rfl⟩
  have he : (⟨A.cut.allCellMap ⟨.inl p, q⟩, hy⟩ : ((nativeInteriorRegion A p ∩ {x | g x ≤ c - A.b/4}) ∪
      range (A.cut.cellMap (.inl p)) : Set (CappedCylinder (U:Set P)))) =
      ⟨nativeInteriorSourceMap A p z, (Set.ext_iff.mp (nativeInteriorSource_range_eq A p) _).mp ⟨z, rfl⟩⟩ :=
    Subtype.ext hsrc.symm
  let w := controlledInteriorFaceHomeomorph A p z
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
  have hpt := actualCut_free_point (F.interior.hk p.val) c (interiorCut A p) (interiorCut_radius_pos A p) (A.qI p)
    ((controlledCompactCollarScales A).interior p) (interiorCut_epsilon A p) q hq hmem
  have hm : (interiorTargetCoordinate A p w : DifferentialGeometry.Topology.Morse.MorseModel 5) =
      freeFaceModel A p q :=
    congrArg Prod.fst (hwval.trans hpt)
  refine ⟨hm ▸ (interiorTargetCoordinate A p w).2, ?_⟩
  rw [controlledAllStrataPastingHomeomorph_on_region A (.inl p) _ hx]
  rw [CrossingFreeFace.regionPair_inl_val A p _ hy]
  rw [he, controlledInteriorLiteralPair_apply]
  show (A.DI p).χ (interiorTargetCoordinate A p w : DifferentialGeometry.Topology.Morse.MorseModel 5) = _
  rw [hm]
end Native

end Chain

section Collar
open ProperCobordism NativeComparisonTransport RegularLevelSmoothTransport ActualRegularMiddleLevelBoundary
open RelativeMarkedTrace

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ}
  {hg : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ g} {lo hi : ℝ} {R : RegularBand U g lo hi}

theorem continuous_collarParam (L s : ℝ) : Continuous (collarParam L s) :=
  continuous_projIcc.comp ((continuous_id.sub continuous_const).div_const _)

theorem collarParam_left {L s : ℝ} : collarParam L s L = 0 := by
  unfold collarParam; rw [sub_self, zero_div, Set.projIcc_left]; rfl

theorem collarParam_right {L s : ℝ} (h : L < s) : collarParam L s s = 1 := by
  unfold collarParam; rw [div_self (sub_ne_zero.2 h.ne'), Set.projIcc_right]; rfl

section Correction
variable (B : SmoothTransportFamily U g hg lo hi R) {L s : ℝ} (hlo : lo < L) (hLs : L < s) (hshi : s ≤ hi)

theorem flow_flow_neg (x : CappedCylinder (U:Set P)) (a : ℝ) :
    B.dynamics.flow (B.dynamics.flow x a) (-a) = x := by
  rw [← B.dynamics.add, neg_add_cancel, B.dynamics.zero]

include hlo hLs hshi in
theorem flow_level_back (z : FullLevel U g s) {t : ℝ} (ht1 : L ≤ t) (ht2 : t ≤ s) :
    g (B.dynamics.flow z.val (s - t)) = t := by
  rw [B.dynamics.value z.val _ (by rw [z.property]; exact ⟨by linarith, hshi⟩)
    (by rw [z.property]; exact ⟨by linarith, by linarith⟩), z.property]
  ring

include hlo hLs hshi in
theorem faceProjection_flow_back (z : FullLevel U g s) {t : ℝ} (ht1 : L ≤ t) (ht2 : t ≤ s) :
    faceProjection B s (B.dynamics.flow z.val (s - t)) = z.val := by
  unfold faceProjection
  rw [flow_level_back B hlo hLs hshi z ht1 ht2, show t - s = -(s - t) by ring, flow_flow_neg]

theorem flow_faceProjection (x : CappedCylinder (U:Set P)) :
    B.dynamics.flow (faceProjection B s x) (s - g x) = x := by
  unfold faceProjection; rw [show s - g x = -(g x - s) by ring, flow_flow_neg]

include hlo hLs hshi in
/-- The level-`s` point on the SAME `B` flow line through a collar point. -/
def levelPoint (y : ({x | g x ≤ s} : Set (CappedCylinder (U:Set P)))) (h : L ≤ g y.val) : FullLevel U g s :=
  ⟨faceProjection B s y.val, faceProjection_level B ⟨by linarith, hshi⟩
    ⟨by linarith, by have hy : g y.val ≤ s := y.2; linarith⟩⟩

include hlo hLs hshi in
/-- One collar step: flow to the level `s`, apply `Φ` at the collar parameter, flow back. -/
def collarStep (Φ : unitInterval → FullLevel U g s → FullLevel U g s)
    (y : ({x | g x ≤ s} : Set (CappedCylinder (U:Set P)))) (h : L ≤ g y.val) :
    ({x | g x ≤ s} : Set (CappedCylinder (U:Set P))) :=
  ⟨B.dynamics.flow (Φ (collarParam L s (g y.val)) (levelPoint B hlo hLs hshi y h)).val (s - g y.val), by
    show g _ ≤ s
    rw [flow_level_back B hlo hLs hshi _ h y.2]; exact y.2⟩

include hlo hLs hshi in
/-- The glued collar map: the identity on `g ≤ L`, the collar step above. -/
def collarMap (Φ : unitInterval → FullLevel U g s → FullLevel U g s)
    (y : ({x | g x ≤ s} : Set (CappedCylinder (U:Set P)))) : ({x | g x ≤ s} : Set (CappedCylinder (U:Set P))) :=
  if g y.val ≤ L then y else if h : L ≤ g y.val then collarStep B hlo hLs hshi Φ y h else y

variable (Φ Ψ : unitInterval → FullLevel U g s → FullLevel U g s)

theorem collarStep_level (y : ({x | g x ≤ s} : Set (CappedCylinder (U:Set P)))) (h : L ≤ g y.val) :
    g (collarStep B hlo hLs hshi Φ y h).val = g y.val :=
  flow_level_back B hlo hLs hshi _ h y.2

theorem collarStep_left (hΦ0 : ∀ z, Φ 0 z = z) (y : ({x | g x ≤ s} : Set (CappedCylinder (U:Set P))))
    (h : L ≤ g y.val) (hL : g y.val = L) : collarStep B hlo hLs hshi Φ y h = y := by
  apply Subtype.ext
  show B.dynamics.flow (Φ (collarParam L s (g y.val)) (levelPoint B hlo hLs hshi y h)).val (s - g y.val) = y.val
  rw [hL, collarParam_left, hΦ0]
  have hf := flow_faceProjection B (s := s) y.val
  rw [hL] at hf
  exact hf

theorem collarMap_of_le (y : ({x | g x ≤ s} : Set (CappedCylinder (U:Set P)))) (h : g y.val ≤ L) :
    collarMap B hlo hLs hshi Φ y = y := by
  unfold collarMap; rw [ite_eq_left h]

theorem collarMap_of_ge (hΦ0 : ∀ z, Φ 0 z = z) (y : ({x | g x ≤ s} : Set (CappedCylinder (U:Set P))))
    (h : L ≤ g y.val) : collarMap B hlo hLs hshi Φ y = collarStep B hlo hLs hshi Φ y h := by
  unfold collarMap
  by_cases hyL : g y.val ≤ L
  · rw [ite_eq_left hyL]; exact (collarStep_left B hlo hLs hshi Φ hΦ0 y h (le_antisymm hyL h)).symm
  · rw [ite_eq_right hyL, dite_eq_left h]

theorem continuous_collarMap (hΦ0 : ∀ z, Φ 0 z = z)
    (hΦc : Continuous (fun z : unitInterval × FullLevel U g s => Φ z.1 z.2)) :
    Continuous (collarMap B hlo hLs hshi Φ) := by
  have hgc : Continuous fun y : ({x | g x ≤ s} : Set (CappedCylinder (U:Set P))) => g y.val :=
    hg.continuous.comp continuous_subtype_val
  have hfl : Continuous fun q : ℝ × CappedCylinder (U:Set P) => B.dynamics.flow q.2 q.1 :=
    B.dynamics.smooth.continuous
  have hstep : Continuous fun y : ({y : ({x | g x ≤ s} : Set (CappedCylinder (U:Set P))) | L ≤ g y.val} :
      Set _) => collarStep B hlo hLs hshi Φ y.1 y.2 := by
    apply Continuous.subtype_mk
    have hg1 : Continuous fun y : ({y : ({x | g x ≤ s} : Set (CappedCylinder (U:Set P))) | L ≤ g y.val} :
        Set _) => g y.1.val := hgc.comp continuous_subtype_val
    have hlp : Continuous fun y : ({y : ({x | g x ≤ s} : Set (CappedCylinder (U:Set P))) | L ≤ g y.val} :
        Set _) => levelPoint B hlo hLs hshi y.1 y.2 :=
      Continuous.subtype_mk ((continuous_faceProjection B s).comp
        (continuous_subtype_val.comp continuous_subtype_val)) _
    have hΦy : Continuous fun y : ({y : ({x | g x ≤ s} : Set (CappedCylinder (U:Set P))) | L ≤ g y.val} :
        Set _) => (Φ (collarParam L s (g y.1.val)) (levelPoint B hlo hLs hshi y.1 y.2)).val :=
      continuous_subtype_val.comp (hΦc.comp (((continuous_collarParam L s).comp hg1).prodMk hlp))
    exact hfl.comp ((continuous_const.sub hg1).prodMk hΦy)
  unfold collarMap
  refine continuous_if_le hgc continuous_const continuousOn_id ?_ ?_
  · rw [continuousOn_iff_continuous_domRestrict]
    convert hstep using 1
    funext y
    exact dite_eq_left y.2
  · intro y hL
    rw [dite_eq_left (le_of_eq hL.symm)]
    exact (collarStep_left B hlo hLs hshi Φ hΦ0 y _ hL).symm

theorem collarStep_inv (hΦΨ : ∀ t z, Ψ t (Φ t z) = z)
    (y : ({x | g x ≤ s} : Set (CappedCylinder (U:Set P)))) (h : L ≤ g y.val)
    (y' : ({x | g x ≤ s} : Set (CappedCylinder (U:Set P)))) (h' : L ≤ g y'.val)
    (hy' : y'.val = (collarStep B hlo hLs hshi Φ y h).val) :
    (collarStep B hlo hLs hshi Ψ y' h').val = y.val := by
  have hgy : g y'.val = g y.val := by rw [hy']; exact collarStep_level B hlo hLs hshi Φ y h
  have e2 : levelPoint B hlo hLs hshi y' h' = Φ (collarParam L s (g y.val)) (levelPoint B hlo hLs hshi y h) :=
    Subtype.ext (by
      show faceProjection B s y'.val = _
      rw [hy']
      exact faceProjection_flow_back B hlo hLs hshi _ h y.2)
  show B.dynamics.flow (Ψ (collarParam L s (g y'.val)) (levelPoint B hlo hLs hshi y' h')).val (s - g y'.val) = y.val
  rw [e2, hgy, hΦΨ]
  exact flow_faceProjection B y.val

theorem collarMap_inv (hΦ0 : ∀ z, Φ 0 z = z) (hΨ0 : ∀ z, Ψ 0 z = z) (hΦΨ : ∀ t z, Ψ t (Φ t z) = z)
    (y : ({x | g x ≤ s} : Set (CappedCylinder (U:Set P)))) :
    collarMap B hlo hLs hshi Ψ (collarMap B hlo hLs hshi Φ y) = y := by
  by_cases hyL : g y.val ≤ L
  · rw [collarMap_of_le B hlo hLs hshi Φ y hyL, collarMap_of_le B hlo hLs hshi Ψ y hyL]
  · have h : L ≤ g y.val := (not_le.mp hyL).le
    have h' : L ≤ g (collarStep B hlo hLs hshi Φ y h).val := by
      rw [collarStep_level B hlo hLs hshi Φ y h]; exact h
    rw [collarMap_of_ge B hlo hLs hshi Φ hΦ0 y h, collarMap_of_ge B hlo hLs hshi Ψ hΨ0 _ h']
    exact Subtype.ext (collarStep_inv B hlo hLs hshi Φ Ψ hΦΨ y h _ h' rfl)

variable (K : unitInterval → (FullLevel U g s ≃ₜ FullLevel U g s)) (hK : IsLevelIsotopy K)

omit [ChartedSpace Euclidean4 P] [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] in
include hK in
theorem isotopy_zero (z : FullLevel U g s) : K 0 z = z := by rw [hK.1]; rfl

omit [ChartedSpace Euclidean4 P] [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] in
include hK in
theorem isotopy_symm_zero (z : FullLevel U g s) : (K 0).symm z = z := by rw [hK.1]; rfl

include hlo hLs hshi hK in
/-- The actual relative collar correction of `{g ≤ s}` built from the level isotopy `K` along the SAME flow of `B`. -/
def collarCorrection : ({x | g x ≤ s} : Set (CappedCylinder (U:Set P))) ≃ₜ
    ({x | g x ≤ s} : Set (CappedCylinder (U:Set P))) where
  toFun := collarMap B hlo hLs hshi (fun t => K t)
  invFun := collarMap B hlo hLs hshi (fun t => (K t).symm)
  left_inv y := collarMap_inv B hlo hLs hshi _ _ (isotopy_zero K hK) (isotopy_symm_zero K hK)
    (fun t z => (K t).symm_apply_apply z) y
  right_inv y := collarMap_inv B hlo hLs hshi _ _ (isotopy_symm_zero K hK) (isotopy_zero K hK)
    (fun t z => (K t).apply_symm_apply z) y
  continuous_toFun := continuous_collarMap B hlo hLs hshi _ (isotopy_zero K hK) hK.2.1
  continuous_invFun := continuous_collarMap B hlo hLs hshi _ (isotopy_symm_zero K hK) hK.2.2.1

end Correction

section Laws
variable (B : SmoothTransportFamily U g hg lo hi R) {L s : ℝ} (hlo : lo < L) (hLs : L < s) (hshi : s ≤ hi)
variable (Φ : unitInterval → FullLevel U g s → FullLevel U g s) (hΦ0 : ∀ z, Φ 0 z = z)
include hΦ0

theorem collarMap_level (y : ({x | g x ≤ s} : Set (CappedCylinder (U:Set P)))) :
    g (collarMap B hlo hLs hshi Φ y).val = g y.val := by
  by_cases hyL : g y.val ≤ L
  · rw [collarMap_of_le B hlo hLs hshi Φ y hyL]
  · rw [collarMap_of_ge B hlo hLs hshi Φ hΦ0 y (not_le.mp hyL).le]
    exact collarStep_level B hlo hLs hshi Φ y _

theorem collarMap_formula (y : ({x | g x ≤ s} : Set (CappedCylinder (U:Set P)))) (h : L ≤ g y.val)
    (z : FullLevel U g s) (hz : z.val = faceProjection B s y.val) :
    (collarMap B hlo hLs hshi Φ y).val = B.dynamics.flow (Φ (collarParam L s (g y.val)) z).val (s - g y.val) := by
  rw [collarMap_of_ge B hlo hLs hshi Φ hΦ0 y h]
  show B.dynamics.flow (Φ (collarParam L s (g y.val)) (levelPoint B hlo hLs hshi y h)).val (s - g y.val) = _
  rw [show levelPoint B hlo hLs hshi y h = z from Subtype.ext hz.symm]

theorem collarMap_on_level (z : FullLevel U g s) :
    (collarMap B hlo hLs hshi Φ ⟨z.val, le_of_eq z.property⟩).val = (Φ 1 z).val := by
  have hzs : g z.val = s := z.property
  have hz : z.val = faceProjection B s z.val := by
    unfold faceProjection; rw [hzs, sub_self, B.dynamics.zero]
  rw [collarMap_formula B hlo hLs hshi Φ hΦ0 ⟨z.val, le_of_eq z.property⟩ (by rw [← hzs] at hLs; exact hLs.le) z hz]
  show B.dynamics.flow (Φ (collarParam L s (g z.val)) z).val (s - g z.val) = _
  rw [hzs, collarParam_right hLs, sub_self, B.dynamics.zero]

theorem collarMap_ends
    (hΦe : ∀ t z, ((Φ t z).val ∈ range (bottom (U:Set P)) ↔ z.val ∈ range (bottom (U:Set P))) ∧
      ((Φ t z).val ∈ range (top (U:Set P)) ↔ z.val ∈ range (top (U:Set P))))
    (y : ({x | g x ≤ s} : Set (CappedCylinder (U:Set P)))) :
    ((collarMap B hlo hLs hshi Φ y).val ∈ range (bottom (U:Set P)) ↔ y.val ∈ range (bottom (U:Set P))) ∧
      ((collarMap B hlo hLs hshi Φ y).val ∈ range (top (U:Set P)) ↔ y.val ∈ range (top (U:Set P))) := by
  by_cases hyL : g y.val ≤ L
  · rw [collarMap_of_le B hlo hLs hshi Φ y hyL]; exact ⟨Iff.rfl, Iff.rfl⟩
  · have h : L ≤ g y.val := (not_le.mp hyL).le
    rw [collarMap_of_ge B hlo hLs hshi Φ hΦ0 y h]
    show (B.dynamics.flow (Φ (collarParam L s (g y.val)) (levelPoint B hlo hLs hshi y h)).val (s - g y.val) ∈
        range (bottom (U:Set P)) ↔ _) ∧
      (B.dynamics.flow (Φ (collarParam L s (g y.val)) (levelPoint B hlo hLs hshi y h)).val (s - g y.val) ∈
        range (top (U:Set P)) ↔ _)
    have e1 := B.dynamics.ends (Φ (collarParam L s (g y.val)) (levelPoint B hlo hLs hshi y h)).val (s - g y.val)
    have e2 := hΦe (collarParam L s (g y.val)) (levelPoint B hlo hLs hshi y h)
    have e3 := B.dynamics.ends y.val (g y.val - s)
    exact ⟨e1.1.trans (e2.1.trans e3.1), e1.2.trans (e2.2.trans e3.2)⟩
end Laws

section Correct
variable (B : SmoothTransportFamily U g hg lo hi R) {L s : ℝ} (hlo : lo < L) (hLs : L < s) (hshi : s ≤ hi)
  (K : unitInterval → (FullLevel U g s ≃ₜ FullLevel U g s)) (hK : IsLevelIsotopy K)

omit [ChartedSpace Euclidean4 P] [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] in
include hK in
theorem isotopy_symm_ends (t : unitInterval) (z : FullLevel U g s) :
    (((K t).symm z).val ∈ range (bottom (U:Set P)) ↔ z.val ∈ range (bottom (U:Set P))) ∧
      (((K t).symm z).val ∈ range (top (U:Set P)) ↔ z.val ∈ range (top (U:Set P))) := by
  have h := hK.2.2.2 t ((K t).symm z)
  rw [Homeomorph.apply_symm_apply] at h
  exact ⟨h.1.symm, h.2.symm⟩

/-- CP2, the collar laws of the actual correction. -/
theorem correctionLaws_holds : CorrectionLaws B L K (collarCorrection B hlo hLs hshi K hK) := by
  have h0 := isotopy_zero K hK
  have h0' := isotopy_symm_zero K hK
  refine ⟨fun y hy => ⟨collarMap_of_le B hlo hLs hshi _ y hy, collarMap_of_le B hlo hLs hshi _ y hy⟩,
    fun y => ⟨collarMap_level B hlo hLs hshi _ h0 y, collarMap_level B hlo hLs hshi _ h0' y⟩,
    fun y h z hz => ⟨collarMap_formula B hlo hLs hshi _ h0 y h z hz, collarMap_formula B hlo hLs hshi _ h0' y h z hz⟩,
    fun z => ⟨collarMap_on_level B hlo hLs hshi _ h0 z, collarMap_on_level B hlo hLs hshi _ h0' z⟩,
    collarMap_ends B hlo hLs hshi _ h0 hK.2.2.2, collarMap_ends B hlo hLs hshi _ h0' (isotopy_symm_ends K hK)⟩
end Correct

section Conditional
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment DifferentialGeometry.Topology.Morse.ManifoldCellAttachment
open CountableMorseSupplier
open ProperJointHandles AllStrataCommonCut ActualJointRoundingContract HCAllStrataCriticalValueContract
open ControlledAllStrataAttachment ActualJointGlobalRegularFamily NativeJointSuspension
open ProperMorseHandleAttachment ProperMorseHandleCharts ActualSmoothMorseNormalProducts ActualMorseLevelSpheres
open FramedSphereTransport ActualCommonLevelPair
variable {f₀ : P→ℝ} {f₁ : U→ℝ} {u v : ℝ} {N : Set (CappedCylinder (U:Set P))}

/-- CP2: the conditional correction for ANY trace `H` whose free face lies on the level `s` and which keeps the deep
lower copies, on the SAME band `B` with `lo < c + b/4 - ε < s ≤ hi`. -/
theorem conditionalCorrection_holds {F : JointFamily U g f₀ f₁ u v N} {c ρ : ℝ} (A : JointRoundings F c ρ)
    (B : SmoothTransportFamily U g hg lo hi R) (D₂ : MorseChart 5 2 two_le_five c fiveModel g) (ε : ℝ)
    (H : A.cut.adjunction ≃ₜ ({x | g x ≤ c+(handleRadius D₂)^2/2} : Set (CappedCylinder (U:Set P))))
    (p : InteriorAt (g:=g) (u:=u) (v:=v) c)
    (hlo : lo < c + A.b/4 - ε) (hLs : c + A.b/4 - ε < c+(handleRadius D₂)^2/2)
    (hshi : c+(handleRadius D₂)^2/2 ≤ hi) (hdeep : c - A.b < c + A.b/4 - ε)
    (hHdeep : ∀ x : A.cut.lowerSet, g x.val ≤ c - A.b → (H (A.cut.lowerCopy x)).val = x.val)
    (hlev : ∀ q ∈ cutFreeFace F c p, g (H (A.cut.cellCopy ⟨.inl p, q⟩)).val = c+(handleRadius D₂)^2/2) :
    ConditionalCorrection F c ρ A B D₂ ε H p := by
  intro κ K hκ hκr hK hK1
  let J := collarCorrection B hlo hLs hshi K hK
  have hlaws := correctionLaws_holds B hlo hLs hshi K hK
  have hJlev : ∀ q (hq : q ∈ cutFreeFace F c p), (J (H (A.cut.cellCopy ⟨.inl p, q⟩))).val =
      (K 1 ⟨(H (A.cut.cellCopy ⟨.inl p, q⟩)).val, hlev q hq⟩).val :=
    fun q hq => (hlaws.2.2.2.1 ⟨(H (A.cut.cellCopy ⟨.inl p, q⟩)).val, hlev q hq⟩).1
  have himage : (fun q => (J (H (A.cut.cellCopy ⟨.inl p, q⟩))).val) '' cutFreeFace F c p =
      (fun w : BeltTubeDomain D₂ => (beltTubeMap D₂ w).val) '' {w | ‖w.1.val‖ ≤ κ} := by
    ext x; constructor
    · rintro ⟨q, hq, rfl⟩
      have hmem : K 1 ⟨_, hlev q hq⟩ ∈ domeSubtube D₂ κ := hK1 ▸ ⟨_, ⟨q, hq, rfl⟩, rfl⟩
      obtain ⟨w, hw, hwx⟩ := hmem
      refine ⟨w, hw, ?_⟩
      show (beltTubeMap D₂ w).val = (J (H (A.cut.cellCopy ⟨.inl p, q⟩))).val
      rw [hJlev q hq]; exact hwx.symm
    · rintro ⟨w, hw, rfl⟩
      have hmem : (⟨(beltTubeMap D₂ w).val, (beltTubeMap D₂ w).property⟩ :
          FullLevel U g (c+(handleRadius D₂)^2/2)) ∈ domeSubtube D₂ κ := ⟨w, hw, rfl⟩
      rw [← hK1] at hmem
      obtain ⟨z, ⟨q, hq, hzq⟩, hz⟩ := hmem
      refine ⟨q, hq, ?_⟩
      show (J (H (A.cut.cellCopy ⟨.inl p, q⟩))).val = (beltTubeMap D₂ w).val
      rw [hJlev q hq]
      have : (⟨(H (A.cut.cellCopy ⟨.inl p, q⟩)).val, hlev q hq⟩ : FullLevel U g (c+(handleRadius D₂)^2/2)) = z :=
        Subtype.ext hzq.symm
      rw [this, hz]
  refine ⟨J, hlaws, ?_, himage, J, κ, hκ, hκr, fun y hy => (hlaws.1 y hy).1, himage⟩
  intro x hx
  have h1 := hHdeep x hx
  have hy : g (H (A.cut.lowerCopy x)).val ≤ c + A.b/4 - ε := by rw [h1]; linarith
  rw [(hlaws.1 _ hy).1, h1]
end Conditional

end Collar

section Coordinates
open ProperCobordism DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment DifferentialGeometry.Topology.Morse.ManifoldCellAttachment
open ProperJointHandles AllStrataCommonCut ActualJointRoundingContract ProperMorseHandleCharts
open ActualSmoothMorseNormalProducts
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
attribute [local instance] CappedBoundary.cappedChartedSpace
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {f₀ : P→ℝ} {f₁ : U→ℝ} {u v c ρ : ℝ}
  {N : Set (CappedCylinder (U:Set P))} {F : JointFamily U g f₀ f₁ u v N}

/-- The transported chart has literally the same `χ`. -/
theorem toIndexTwo_χ {k : ℕ} {hk : k ≤ 5} {c' c₀ : ℝ} (D : MorseChart 5 k hk c' fiveModel g) (hk2 : k = 2)
    (hc : c' = c₀) (m : MorseModel 5) : (toIndexTwo D hk2 hc).χ m = D.χ m := by
  subst hk2; subst hc; rfl

/-- The actual smooth cap is positive on the whole free-face range `t ≤ 2ε + r²` (using `δ < r²`). -/
theorem smoothCap_pos {ε r δ t : ℝ} (ht : t ≤ 2*ε + r^2) (hδ : 0 < δ) (hδr : δ < r^2) :
    0 < smoothCap ε r δ t := by
  unfold smoothCap
  have h0 := Real.smoothTransition.nonneg ((t - (r^2 + 2*ε - δ)) / (2*δ))
  have h1 := Real.smoothTransition.le_one ((t - (r^2 + 2*ε - δ)) / (2*δ))
  by_cases hc : t - (r^2 + 2*ε - δ) ≤ 0
  · rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg hc (by positivity))]
    nlinarith
  · push Not at hc
    have : 0 ≤ (t - 2*ε - r^2) * (Real.smoothTransition ((t - (r^2 + 2*ε - δ)) / (2*δ)) - 1) :=
      mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
    nlinarith

/-- CP1, the exact inverse normal coordinates of the actual free face. -/
theorem freeFaceModel_coords (A : JointRoundings F c ρ) (p : InteriorAt (g:=g) (u:=u) (v:=v) c)
    (q : cellSpace F c (.inl p)) (hq : q ∈ RelativeMarkedTrace.cutFreeFace F c p) :
    (q.1 : EuclideanSpace ℝ (Fin (F.interior.k p.val))) =
        (Real.sqrt (2*(A.qI p).ε+(A.qI p).r^2))⁻¹ • negPart (F.interior.hk p.val) (freeFaceModel A p q) ∧
      (q.2 : EuclideanSpace ℝ (Fin (5-F.interior.k p.val))) =
        ‖posPart (F.interior.hk p.val) (freeFaceModel A p q)‖⁻¹ •
          posPart (F.interior.hk p.val) (freeFaceModel A p q) := by
  have hε := (A.qI p).ε_pos
  have hδ := (A.qI p).δ_pos
  have hδr := (A.qI p).δ_lt
  have hx1 : ‖(q.1 : EuclideanSpace ℝ (Fin (F.interior.k p.val)))‖ ≤ 1 := q.1.2
  have hx2 : ‖(q.2 : EuclideanSpace ℝ (Fin (5-F.interior.k p.val)))‖ = 1 := hq
  have hr2 : 0 < (A.qI p).r^2 := hδ.trans hδr
  have hsc : 0 < smoothCap (A.qI p).ε (A.qI p).r (A.qI p).δ
      ((2*(A.qI p).ε+(A.qI p).r^2)*‖(q.1 : EuclideanSpace ℝ (Fin (F.interior.k p.val)))‖^2) := by
    refine smoothCap_pos ?_ hδ hδr
    have : ‖(q.1 : EuclideanSpace ℝ (Fin (F.interior.k p.val)))‖^2 ≤ 1 := by nlinarith [norm_nonneg (q.1 : EuclideanSpace ℝ (Fin (F.interior.k p.val)))]
    nlinarith
  have hA : 0 < Real.sqrt (2*(A.qI p).ε+(A.qI p).r^2) := Real.sqrt_pos.2 (by positivity)
  have hS := Real.sqrt_pos.2 hsc
  unfold freeFaceModel
  rw [negPart_recombine, posPart_recombine]
  refine ⟨?_, ?_⟩
  · rw [smul_smul, inv_mul_cancel₀ hA.ne', one_smul]
  · rw [norm_smul, hx2, mul_one, Real.norm_eq_abs, abs_of_pos hS, smul_smul, inv_mul_cancel₀ hS.ne', one_smul]

/-- CP1: the actual free-face model point determines the free-face parameter. -/
theorem freeFaceModel_injective (A : JointRoundings F c ρ) (p : InteriorAt (g:=g) (u:=u) (v:=v) c)
    (q : cellSpace F c (.inl p)) (hq : q ∈ RelativeMarkedTrace.cutFreeFace F c p)
    (q' : cellSpace F c (.inl p)) (hq' : q' ∈ RelativeMarkedTrace.cutFreeFace F c p)
    (h : freeFaceModel A p q = freeFaceModel A p q') : q = q' := by
  have h1 := freeFaceModel_coords A p q hq
  have h2 := freeFaceModel_coords A p q' hq'
  rw [h] at h1
  exact Prod.ext (Subtype.ext (h1.1.trans h2.1.symm)) (Subtype.ext (h1.2.trans h2.2.symm))
end Coordinates

section Assembly
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment DifferentialGeometry.Topology.Morse.ManifoldCellAttachment
open ProperCobordism NativeComparisonTransport CountableMorseSupplier RegularLevelSmoothTransport
open ProperJointHandles AllStrataCommonCut ActualJointRoundingContract HCAllStrataCriticalValueContract
open ControlledAllStrataAttachment ActualJointGlobalRegularFamily NativeJointSuspension
open ProperMorseHandleAttachment ProperMorseHandleCharts ActualSmoothMorseNormalProducts ActualMorseLevelSpheres
open ActualRegularMiddleLevelBoundary FramedSphereTransport ActualCommonLevelPair RelativeMarkedTrace
open SingleCrossingThickOverlap ActualNativeInteriorPair
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {f₀ : P→ℝ} {f₁ : U→ℝ} {u v : ℝ}
  {N : Set (CappedCylinder (U:Set P))}

/-- **L2c-ii producer for the actual index-two point**: CP1 and the conditional CP2 correction. -/
theorem tubeCorrectionTarget_holds :
    tubeCorrectionTarget (U := U) (g := g) (f₀ := f₀) (f₁ := f₁) (u := u) (v := v) (N := N) := by
  intro A₀ F hends c hc c₃ G p hk2 hdome
  have hχ0 : ∀ m, (indexTwoChart F p hk2).χ m = (F.interior.D p.val).χ m :=
    fun m => toIndexTwo_χ (F.interior.D p.val) hk2 p.property m
  set D₂ := indexTwoChart F p hk2 with hD₂
  obtain ⟨ρ, A, S, E, e, a, hρ, hρη, hES, hevalue, hefix, heifix, -, -, hdeep, ha, -, halowerfix, hacell,
    -, hlevel, hcellLevel⟩ := CrossingFreeFace.crossingFreeFaceTarget_holds A₀ F hends c hc D₂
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
  obtain ⟨B, hbelt, -⟩ := exists_original_morse_framed_band_transport A₀ hreg hB hT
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
  -- CP1: the SAME chart
  have hχ : ∀ m, (A.DI p).χ m = D₂.χ m := fun m => by rw [(A.sameI p).1, hχ0]
  -- CP1: the actual free-face point formulas
  have hPpt := fun q (hq : q ∈ cutFreeFace F c p) => pasting_free_face_point A p q hq
  have he : ∀ q ∈ cutFreeFace F c p, (e ⟨A.cut.allCellMap ⟨.inl p, q⟩, Or.inr ⟨⟨.inl p, q⟩, rfl⟩⟩).val =
      E ((A.DI p).χ (freeFaceModel A p q)) := fun q hq => (hevalue _).trans (congrArg E (hPpt q hq).2)
  have hH : ∀ q ∈ cutFreeFace F c p, (H (A.cut.cellCopy ⟨.inl p, q⟩)).val =
      B.dynamics.flow (E ((A.DI p).χ (freeFaceModel A p q))) (c + A.b/4 - (c+(handleRadius D₂)^2/2)) := by
    intro q hq
    show (collarHomeo B hε hlo hℓs hshi (a (A.cut.cellCopy ⟨.inl p, q⟩))).val = _
    rw [hψ1, hcellLevel p q hq, collarLift_ell hε, hacell, he q hq]
  have hlev : ∀ q ∈ cutFreeFace F c p,
      g (H (A.cut.cellCopy ⟨.inl p, q⟩)).val = c+(handleRadius D₂)^2/2 := by
    intro q hq
    show g (collarHomeo B hε hlo hℓs hshi (a (A.cut.cellCopy ⟨.inl p, q⟩))).val = _
    rw [hψ2, hcellLevel p q hq, collarLift_ell hε]
  -- CP1: the actual free face is a closed embedded `D² × S²` in the level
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
  refine ⟨ρ, A, S, E, e, a, hρ, hρη, hES, hevalue, hefix, heifix, hdeep, ha, halowerfix, hacell, hlevel p,
    hℓs, _, _, _, B, A.b/16, hs, hℓ, hhi, hε, hlo, hshi, hsub, by linarith, hbelt c D₂ hs _ hhi,
    openFaceCollar_holds B D₂ _, ψ, H, collarLaws_holds B D₂ hs hℓ hε hlo hℓs hshi, fun z => rfl,
    hHdeep, ?_, ?_, fun w => hdome' w, fun z => hends' (a z), hχ, fun q hq => (hPpt q hq).2, he, hH,
    ⟨hlev, hemb, hrange⟩, fun q hq => freeFaceModel_coords A p q hq,
    fun q hq q' hq' => freeFaceModel_injective A p q hq q' hq',
    conditionalCorrection_holds A B D₂ (A.b/16) H p hlo (by linarith) hshi.le (by linarith) hHdeep hlev⟩
  · intro w
    show collarHomeo B hε hlo hℓs hshi (a (a.symm _)) = _
    rw [Homeomorph.apply_symm_apply]
    exact Subtype.ext (hface w)
  · intro w
    show a.symm ((collarHomeo B hε hlo hℓs hshi).symm _) = _
    congr 1
    exact Subtype.ext (hface' w)
end Assembly

section Leaf
open ProperCobordism NativeComparisonTransport RegularLevelSmoothTransport ActualRegularMiddleLevelBoundary
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment DifferentialGeometry.Topology.Morse.ManifoldCellAttachment
open ProperJointHandles AllStrataCommonCut ActualJointRoundingContract ProperMorseHandleAttachment
open ProperMorseHandleCharts ActualSmoothMorseNormalProducts ActualMorseLevelSpheres RelativeMarkedTrace
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ}
  {hg : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ g} {lo hi : ℝ} {R : RegularBand U g lo hi}
  {f₀ : P→ℝ} {f₁ : U→ℝ} {u v : ℝ} {N : Set (CappedCylinder (U:Set P))}

/-- The EXACT remaining leaf. Given the proved conditional correction, the unconditional raw L2c-ii conclusion for
these data is EQUIVALENT to the level isotopy of the actual free-face image onto some closed dome sub-tube. -/
theorem unconditional_iff_leaf {F : JointFamily U g f₀ f₁ u v N} {c ρ : ℝ} {A : JointRoundings F c ρ}
    {B : SmoothTransportFamily U g hg lo hi R} {D₂ : MorseChart 5 2 two_le_five c fiveModel g} {ε : ℝ}
    {H : A.cut.adjunction ≃ₜ ({x | g x ≤ c+(handleRadius D₂)^2/2} : Set (CappedCylinder (U:Set P)))}
    {p : InteriorAt (g:=g) (u:=u) (v:=v) c} (h : ConditionalCorrection F c ρ A B D₂ ε H p) :
    UnconditionalCorrection F c ρ A B D₂ ε H p ↔
      ∃ κ : ℝ, 0 < κ ∧ κ < handleRadius D₂ ∧ LevelTubeIsotopy (freeFaceLevelImage A H p) (domeSubtube D₂ κ) := by
  constructor
  · rintro ⟨κ, K, J, hκ, hκr, hK, hK1, -⟩
    exact ⟨κ, hκ, hκr, K, hK, hK1⟩
  · rintro ⟨κ, hκ, hκr, K, hK, hK1⟩
    obtain ⟨J, hJ1, hJ2, hJ3, hJ4⟩ := h κ K hκ hκr hK hK1
    exact ⟨κ, K, J, hκ, hκr, hK, hK1, hJ1, hJ2, hJ3, hJ4⟩
end Leaf

end Poincare4D.ActualTubeCorrection

#print axioms Poincare4D.ActualTubeCorrection.pasting_free_face_point
#print axioms Poincare4D.ActualTubeCorrection.collarCorrection
#print axioms Poincare4D.ActualTubeCorrection.conditionalCorrection_holds
#print axioms Poincare4D.ActualTubeCorrection.tubeCorrectionTarget_holds
#print axioms Poincare4D.ActualTubeCorrection.unconditional_iff_leaf
