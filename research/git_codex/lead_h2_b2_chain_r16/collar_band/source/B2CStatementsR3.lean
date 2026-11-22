import B2CStatementsR2

noncomputable section
set_option autoImplicit false
open Set TopologicalSpace Filter
open scoped Manifold ContDiff Topology

namespace Poincare4D.B2S

open ProperCobordism Section10Skeleton NativeComparisonTransport ProperMorseHandleCharts
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse NativeRelativeCriticalSwap

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

private local instance : IsManifold fiveModel ∞ (W U) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ (W U)
  infer_instance

variable {Z : RelTriad U}

/-- The fixed collar is chosen once. The A3 smooth face collars give the
endpoint segments. The A2 carved slab specifies that the side retains whole
longitudinal lines. The A3 adapter must implement those lines in the rounded
carrier, with the prescribed height as time and the prescribed unit field. -/
structure AdmissibleInputR3 (D : BoundaryData Z) where
  toAdmissibleInput : AdmissibleInput Z D
  /-- A3 frontier incidence followed by the buffered A3 collar choice. -/
  frontier_in : frontier Z.carrier ⊆ D.N
  δ : ℝ
  δ_pos : 0 < δ
  δ_lt_half : δ < 1/2
  low : Set (W U)
  high : Set (W U)
  side : Set (W U)
  /-- The closure of the actual fixed set is used along the carrier. -/
  partition : closure D.N ∩ Z.carrier = low ∪ high ∪ side
  low_height : ∀ x ∈ low, D.base x ≤ δ
  high_height : ∀ x ∈ high, 1 - δ ≤ D.base x
  /-- The lower A3 end collar reaches its face in descending time. -/
  low_fiber : ∀ x ∈ low, ∃ T : ℝ, 0 ≤ T ∧ ∃ line : ℝ → W U,
    line 0 = x ∧ line T ∈ Z.lower ∧ MapsTo line (Icc 0 T) low ∧
    IsMIntegralCurveOn (I := fiveModel) line D.Vref (Icc 0 T)
  /-- The upper A3 end collar reaches its face in ascending time. -/
  high_fiber : ∀ x ∈ high, ∃ T : ℝ, T ≤ 0 ∧ ∃ line : ℝ → W U,
    line 0 = x ∧ line T ∈ Z.upper ∧ MapsTo line (Icc T 0) high ∧
    IsMIntegralCurveOn (I := fiveModel) line D.Vref (Icc T 0)
  /-- Bi-invariance along the entire carrier side fiber until its endpoint
  heights. The side-normal coordinate is constant along these A2/A3 lines. -/
  side_fiber : ∀ x ∈ side, ∃ line : ℝ → W U, line 0 = x ∧
    MapsTo line (Icc (D.base x - 1) (D.base x)) side ∧
    IsMIntegralCurveOn (I := fiveModel) line D.Vref (Icc (D.base x - 1) (D.base x)) ∧
    ∀ t ∈ Icc (D.base x - 1) (D.base x), D.base (line t) = D.base x - t
  side_unit : ∀ x ∈ side, dfV fiveModel D.base D.Vref x = -1

variable {D : BoundaryData Z}

/-- All ambient height changes returning a state retain the fixed middle band. -/
def AdmissibleState (A : AdmissibleInputR3 D) :=
  {S : MorseState D // ∀ x ∈ Crit S, S.f x ∈ Ioo A.δ (1 - A.δ)}

/-- The corrected lead's strip convention. The closed working window is
chosen strictly inside the band. This is possible whenever the two critical
heights are in the open band. Field equality is written pointwise because
these fields take values in the tangent fiber at each point. -/
structure B2CStripBand (A : AdmissibleInputR3 D) (S : MorseState D)
    {a b : ℝ} {crit : Finset (W U)} (G : GradientLikeStrip fiveModel S.f a b crit) : Prop where
  a_in : A.δ < a
  b_in : b < 1 - A.δ
  fixed : ∀ x ∈ D.N, G.V x = S.V x
  defect_in : closure {x | S.f x ∈ Icc a b ∧ dfV fiveModel S.f G.V x ≠ -1} ⊆
    originalCancellationRoom D

/-- Initial cutoff data for a true relative two-point strip. The cutoff is
zero outside the carrier and on a neighbourhood of each protected side
point on the one selected regular slice. The room germ elsewhere is to
be derived by transport, not supplied as part of the cutoff. -/
structure B2CBandCutoff (A : AdmissibleInputR3 D) (S : AdmissibleState A)
    (p q : W U) where
  a : ℝ
  b : ℝ
  critical : Finset (W U)
  hp : S.val.f p ∈ Ioo a b
  hq : S.val.f q ∈ Ioo a b
  exact_critical : ∀ x ∈ Z.carrier, x ∈ critical ↔ x ∈ Crit S.val ∧ S.val.f x ∈ Ioo a b
  pair_only : ∀ x ∈ critical, x = p ∨ x = q
  strip : GradientLikeStrip fiveModel S.val.f a b critical
  flow : RelativeGradientFlow strip
  band : B2CStripBand A S.val strip
  c : ℝ
  c_in : c ∈ Ioo a b
  cutoff : W U → ℝ
  smooth : ContMDiffOn fiveModel 𝓘(ℝ,ℝ) ∞ cutoff (S.val.f ⁻¹' Ioo a b)
  unit_interval : ∀ x, cutoff x ∈ Icc 0 1
  constant_in_flow_direction : ∀ x ∈ S.val.f ⁻¹' Ioo a b,
    (mfderiv fiveModel 𝓘(ℝ,ℝ) cutoff x) (strip.V x) = 0
  lower_germ : ∀ᶠ x in 𝓝 p, cutoff x = 0
  upper_germ : ∀ᶠ x in 𝓝 q, cutoff x = 1
  exterior_zero : EqOn cutoff (fun _ => 0) Z.carrierᶜ
  side_slice_germ : ∀ x ∈ A.side, S.val.f x = c → ∀ᶠ y in 𝓝 x, cutoff y = 0
  ends_germ : ∀ x ∈ nativeModel.boundary (W U), S.val.f x ∈ Ioo a b →
    ∀ᶠ y in 𝓝 x, cutoff y = 0

variable (A : AdmissibleInputR3 D)

def B2S1R3 : Prop := Nonempty (AdmissibleState A)

def B2S2R3 : Prop := ∀ S : AdmissibleState A, ∃ T : AdmissibleState A,
    Changes S.val T.val ∧ Ordered T.val ∧ Crit T.val = Crit S.val ∧
      (∀ x ∈ Crit T.val, Index T.val x = Index S.val x)

def B2S7R3 : Prop := ∀ (S : AdmissibleState A) (C : NativePair S.val),
    B2CStripBand A S.val C.strip → OneCrossing C →
    ∃ T : AdmissibleState A, Changes S.val T.val ∧ Crit T.val = Crit S.val \ {C.p,C.q} ∧
      (∀ x ∈ Crit T.val, Index T.val x = Index S.val x)

def B2S3R3 : Prop := B2S7R3 A → Pi1Data Z →
  ∀ S : AdmissibleState A, Ordered S.val →
    ∃ T : AdmissibleState A, Changes S.val T.val ∧ Allowed T.val {k | 1 ≤ k} ∧
      (∀ k, 2 ≤ k → countIndex T.val k = countIndex S.val k)

/-- These local leaves return a Euclidean birth template or a disk move,
not a Morse state. Their ambient consumer B2S6 has the banded output. -/
abbrev B2S4R3 : Prop := B2S4
abbrev B2S5R3 : Prop := B2S5

def B2S6R3 : Prop := B2S4R3 → B2S5R3 → B2S7R3 A → Pi1Data Z →
  ∀ S : AdmissibleState A, Ordered S.val → Allowed S.val {k | 1 ≤ k} →
    ∃ T : AdmissibleState A, Changes S.val T.val ∧ Allowed T.val {k | 2 ≤ k} ∧
      countIndex T.val 3 = countIndex S.val 3 + countIndex S.val 1 ∧
      (∀ k, k ≠ 0 → k ≠ 1 → k ≠ 3 → countIndex T.val k = countIndex S.val k)

def B2S8R3 : Prop :=
  (∃ (Z' : RelTriad U) (D' : BoundaryData Z') (A' : AdmissibleInputR3 D'),
    Z'.carrier = Z.carrier ∧ Z'.lower = Z.upper ∧ Z'.upper = Z.lower ∧
    Z'.side = Z.side ∧ D'.N = D.N ∧ D'.base = (fun x => 1 - D.base x) ∧ A'.δ = A.δ) ∧
  (B2S2R3 A → B2S3R3 A → B2S4R3 → B2S5R3 → B2S6R3 A → B2S7R3 A →
    Pi1Data Z → ∀ S : AdmissibleState A, Allowed S.val {k | 2 ≤ k} →
      ∃ T : AdmissibleState A, Changes S.val T.val ∧ Allowed T.val {2,3})

def B2R3 : Prop := Pi1Data Z →
  ∃ S : AdmissibleState A, Allowed S.val {2,3} ∧ Ordered S.val

theorem b2R3_of_leaves (h1 : B2S1R3 A) (h2 : B2S2R3 A) (h3 : B2S3R3 A)
    (h4 : B2S4R3) (h5 : B2S5R3) (h6 : B2S6R3 A) (h7 : B2S7R3 A) (h8 : B2S8R3 A) :
    B2R3 A := by
  intro hpi
  obtain ⟨S⟩ := h1
  obtain ⟨S', _, ho, _, _⟩ := h2 S
  obtain ⟨T, _, ht, _⟩ := h3 h7 hpi S' ho
  obtain ⟨T', _, hot, heq, hi⟩ := h2 T
  have ht' := allowed_of_reorder heq hi ht
  obtain ⟨R, _, hr, _, _⟩ := h6 h4 h5 h7 hpi T' hot ht'
  obtain ⟨R', _, hr'⟩ := h8.2 h2 h3 h4 h5 h6 h7 hpi R hr
  obtain ⟨F, _, hof, heqf, hif⟩ := h2 R'
  exact ⟨F, allowed_of_reorder heqf hif hr', hof⟩

end Poincare4D.B2S
