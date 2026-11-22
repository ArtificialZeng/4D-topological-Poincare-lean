import A3RTrimAtlas
import B2CStatementsR3
import DifferentialGeometry.Topology.Morse.CriticalPoint

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.H2F
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open NativeComparisonTransport ProperMorseHandleCharts
open B2S DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

private local instance : IsManifold fiveModel ∞ (W U) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ (W U)
  infer_instance

/-- Geometry still required from a compatible marked carving. The
regularity tests and the seed room are derived below. -/
structure A3ProductGerm (Z : RelTriad U) where
  height : W U → ℝ
  smooth : ContMDiff nativeModel 𝓘(ℝ) ∞ height
  height_range : ∀ x ∈ Z.carrier, height x ∈ Icc 0 1
  height_low : ∀ x ∈ Z.lower, height x = 0
  height_high : ∀ x ∈ Z.upper, height x = 1
  height_side : ∀ x : Z.side, height x.val = ((Z.side_chart x).2 : ℝ)
  V : (x : W U) → TangentSpace fiveModel x
  V_smooth : ContMDiff fiveModel (fiveModel.prod 𝓘(ℝ,Fin 5 → ℝ)) ∞
    (fun x => (⟨x,V x⟩ : TangentBundle fiveModel (W U)))
  tangent : ∀ x ∈ Z.side \ (Z.lower ∪ Z.upper),
    ∃ c : ℝ → W U, ContMDiff 𝓘(ℝ) fiveModel ∞ c ∧ c 0 = x ∧
      (∃ ε : ℝ, 0 < ε ∧ ∀ t, |t| < ε → c t ∈ Z.side) ∧
      mfderiv 𝓘(ℝ) fiveModel c 0 1 = V x

/-- The guaranteed traces on the actual product lines and their common
protected neighbourhood. A smaller neighbourhood must keep the lines. -/
structure A3ProtectedBands {Z : RelTriad U} (G : A3ProductGerm Z) where
  near : Opens (W U)
  marked_in : Z.boundary ⊆ near
  frontier_marked : frontier Z.carrier ⊆ Z.boundary
  δ : ℝ
  δ_pos : 0 < δ
  δ_lt_half : δ < 1/2
  low : Set (W U)
  high : Set (W U)
  side : Set (W U)
  partition : closure (near : Set (W U)) ∩ Z.carrier = low ∪ high ∪ side
  low_height : ∀ x ∈ low, G.height x ≤ δ
  high_height : ∀ x ∈ high, 1 - δ ≤ G.height x
  low_descent : ∀ x ∈ low, dfV fiveModel G.height G.V x < 0
  high_descent : ∀ x ∈ high, dfV fiveModel G.height G.V x < 0
  side_unit : ∀ x ∈ side, dfV fiveModel G.height G.V x = -1
  low_fiber : ∀ x ∈ low, ∃ T : ℝ, 0 ≤ T ∧ ∃ line : ℝ → W U,
    line 0 = x ∧ line T ∈ Z.lower ∧ MapsTo line (Icc 0 T) low ∧
    IsMIntegralCurveOn (I := fiveModel) line G.V (Icc 0 T)
  high_fiber : ∀ x ∈ high, ∃ T : ℝ, T ≤ 0 ∧ ∃ line : ℝ → W U,
    line 0 = x ∧ line T ∈ Z.upper ∧ MapsTo line (Icc T 0) high ∧
    IsMIntegralCurveOn (I := fiveModel) line G.V (Icc T 0)
  side_fiber : ∀ x ∈ side, ∃ line : ℝ → W U, line 0 = x ∧
    MapsTo line (Icc (G.height x - 1) (G.height x)) side ∧
    IsMIntegralCurveOn (I := fiveModel) line G.V (Icc (G.height x - 1) (G.height x)) ∧
    ∀ t ∈ Icc (G.height x - 1) (G.height x), G.height (line t) = G.height x - t

variable {Z : RelTriad U} {G : A3ProductGerm Z}

theorem A3ProtectedBands.descent (B : A3ProtectedBands G) :
    ∀ x ∈ closure (B.near : Set (W U)) ∩ Z.carrier, dfV fiveModel G.height G.V x < 0 := by
  intro x hx
  rw [B.partition] at hx
  rcases hx with (hl | hh) | hs
  · exact B.low_descent x hl
  · exact B.high_descent x hh
  · rw [B.side_unit x hs]
    norm_num

def A3ProtectedBands.boundaryData (B : A3ProtectedBands G) : BoundaryData Z where
  base := G.height
  smooth := G.smooth
  N := B.near
  open_N := B.near.isOpen
  faces_in := B.marked_in
  lower := G.height_low
  upper := G.height_high
  side := G.height_side
  range := G.height_range
  regular := by
    intro x hx hc
    have hc' := (isCriticalPointAt_transContinuousLinearEquiv_iff
      nativeModel fiveCoordinates G.height x).2 hc
    change mfderiv fiveModel 𝓘(ℝ) G.height x = 0 at hc'
    have h := B.descent x ⟨subset_closure hx.1,hx.2⟩
    unfold dfV at h
    rw [hc'] at h
    exact (lt_irrefl 0) h
  Vref := G.V
  Vref_smooth := G.V_smooth
  Vref_negative := fun x hx => B.descent x ⟨subset_closure hx.1,hx.2⟩
  side_tangent := G.tangent

theorem A3ProtectedBands.seed_room (B : A3ProtectedBands G)
    {p : W U} (hp : p ∈ interior Z.carrier) (ht : G.height p ∈ Ioo B.δ (1-B.δ))
    (hs : p ∉ B.side) :
    p ∈ interior Z.carrier \ closure B.boundaryData.N := by
  refine ⟨hp,?_⟩
  intro h
  have hx : p ∈ closure (B.near : Set (W U)) ∩ Z.carrier := ⟨h,interior_subset hp⟩
  rw [B.partition] at hx
  rcases hx with (hl | hh) | hside
  · exact ht.1.not_ge (B.low_height p hl)
  · exact ht.2.not_ge (B.high_height p hh)
  · exact hs hside

def A3ProtectedBands.admissibleR3 (B : A3ProtectedBands G)
    (hLower : Z.lower.Nonempty) (hUpper : Z.upper.Nonempty) :
    AdmissibleInputR3 B.boundaryData where
  toAdmissibleInput :=
    { lower_nonempty := hLower
      upper_nonempty := hUpper
      frontier_descent := fun x hx => B.descent x ⟨subset_closure (B.marked_in (B.frontier_marked hx)),
        Z.compact.isClosed.frontier_subset hx⟩
      closed_collar_descent := B.descent }
  frontier_in := B.frontier_marked.trans B.marked_in
  δ := B.δ
  δ_pos := B.δ_pos
  δ_lt_half := B.δ_lt_half
  low := B.low
  high := B.high
  side := B.side
  partition := B.partition
  low_height := B.low_height
  high_height := B.high_height
  low_fiber := B.low_fiber
  high_fiber := B.high_fiber
  side_fiber := B.side_fiber
  side_unit := B.side_unit

/-- One resident on the product side gives genuine residents of both
horizontal marks by its two endpoint parameters. -/
theorem a3_marked_residents (hSide : Z.side.Nonempty) :
    Z.lower.Nonempty ∧ Z.upper.Nonempty := by
  obtain ⟨x,hx⟩ := hSide
  let a := (Z.side_chart ⟨x,hx⟩).1
  let low := Z.side_chart.symm (a,0)
  let high := Z.side_chart.symm (a,1)
  refine ⟨⟨low.val,(Z.side_lower low).2 ?_⟩,⟨high.val,(Z.side_upper high).2 ?_⟩⟩
  · change (Z.side_chart (Z.side_chart.symm (a,0))).2 = 0
    rw [Z.side_chart.apply_symm_apply]
  · change (Z.side_chart (Z.side_chart.symm (a,1))).2 = 1
    rw [Z.side_chart.apply_symm_apply]

open CompactTriadInterface (CollaredFace) in
theorem roundedInput_of_protected_bands (B : A3ProtectedBands G)
    (piece : CorneredPiece Z.carrier)
    (lower : letI := piece.charts; CollaredFace Z.carrier {x | x.val ∈ Z.lower})
    (upper : letI := piece.charts; CollaredFace Z.carrier {x | x.val ∈ Z.upper})
    (side : letI := piece.charts; CollaredFace Z.carrier {x | x.val ∈ Z.side})
    (hSide : Z.side.Nonempty)
    (p : W U) (hp : p ∈ interior Z.carrier)
    (ht : G.height p ∈ Ioo B.δ (1-B.δ)) (hs : p ∉ B.side) :
    ∃ A : RoundedInput Z, Nonempty (AdmissibleInputR3 A.boundaryData) ∧
      p ∈ interior Z.carrier \ closure A.boundaryData.N := by
  obtain ⟨hLower,hUpper⟩ := a3_marked_residents hSide
  let R := B.admissibleR3 hLower hUpper
  have seed := B.seed_room hp ht hs
  exact ⟨⟨piece,lower,upper,side,hSide,B.boundaryData,R.toAdmissibleInput,⟨p,seed⟩⟩,⟨R⟩,seed⟩

end Poincare4D.H2F
