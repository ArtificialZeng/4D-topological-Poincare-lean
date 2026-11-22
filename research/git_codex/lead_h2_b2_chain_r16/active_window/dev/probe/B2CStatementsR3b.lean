import B2CActiveStripBandR3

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

variable {Z : RelTriad U} {D : BoundaryData Z}

/-- Cutoff data for a relative two-point strip with active-window alignment. The cutoff is
zero outside the carrier and on a neighbourhood of each protected side
point on the one selected regular slice. The room germ elsewhere is to
be derived by transport, not supplied as part of the cutoff. -/
structure B2CBandCutoffR3b (A : AdmissibleInputR3 D) (S : AdmissibleState A)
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
  band : B2CActiveStripBand A S.val strip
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

def B2S1R3b : Prop := Nonempty (AdmissibleState A)

def B2S2R3b : Prop := ∀ S : AdmissibleState A, ∃ T : AdmissibleState A,
    Changes S.val T.val ∧ Ordered T.val ∧ Crit T.val = Crit S.val ∧
      (∀ x ∈ Crit T.val, Index T.val x = Index S.val x)

def B2S7R3b : Prop := ∀ (S : AdmissibleState A) (C : NativePair S.val),
    B2CActiveStripBand A S.val C.strip → OneCrossing C →
    ∃ T : AdmissibleState A, Changes S.val T.val ∧ Crit T.val = Crit S.val \ {C.p,C.q} ∧
      (∀ x ∈ Crit T.val, Index T.val x = Index S.val x)

def B2S3R3b : Prop := B2S7R3b A → Pi1Data Z →
  ∀ S : AdmissibleState A, Ordered S.val →
    ∃ T : AdmissibleState A, Changes S.val T.val ∧ Allowed T.val {k | 1 ≤ k} ∧
      (∀ k, 2 ≤ k → countIndex T.val k = countIndex S.val k)

/-- These local leaves return a Euclidean birth template or a disk move,
not a Morse state. Their ambient consumer B2S6 has the banded output. -/
abbrev B2S4R3b : Prop := B2S4
abbrev B2S5R3b : Prop := B2S5

def B2S6R3b : Prop := B2S4R3b → B2S5R3b → B2S7R3b A → Pi1Data Z →
  ∀ S : AdmissibleState A, Ordered S.val → Allowed S.val {k | 1 ≤ k} →
    ∃ T : AdmissibleState A, Changes S.val T.val ∧ Allowed T.val {k | 2 ≤ k} ∧
      countIndex T.val 3 = countIndex S.val 3 + countIndex S.val 1 ∧
      (∀ k, k ≠ 0 → k ≠ 1 → k ≠ 3 → countIndex T.val k = countIndex S.val k)

def B2S8R3b : Prop :=
  (∃ (Z' : RelTriad U) (D' : BoundaryData Z') (A' : AdmissibleInputR3 D'),
    Z'.carrier = Z.carrier ∧ Z'.lower = Z.upper ∧ Z'.upper = Z.lower ∧
    Z'.side = Z.side ∧ D'.N = D.N ∧ D'.base = (fun x => 1 - D.base x) ∧ A'.δ = A.δ) ∧
  (B2S2R3b A → B2S3R3b A → B2S4R3b → B2S5R3b → B2S6R3b A → B2S7R3b A →
    Pi1Data Z → ∀ S : AdmissibleState A, Allowed S.val {k | 2 ≤ k} →
      ∃ T : AdmissibleState A, Changes S.val T.val ∧ Allowed T.val {2,3})

def B2R3b : Prop := Pi1Data Z →
  ∃ S : AdmissibleState A, Allowed S.val {2,3} ∧ Ordered S.val

theorem b2R3b_of_leaves (h1 : B2S1R3b A) (h2 : B2S2R3b A) (h3 : B2S3R3b A)
    (h4 : B2S4R3b) (h5 : B2S5R3b) (h6 : B2S6R3b A) (h7 : B2S7R3b A) (h8 : B2S8R3b A) :
    B2R3b A := by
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
