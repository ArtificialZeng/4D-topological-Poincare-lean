import CompactFootStraightening
import DifferentialGeometry.Topology.Manifold.PartialDiffeomorph

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
open Set Function Filter Topology
open scoped Manifold ContDiff

namespace Poincare4D.ActualOpenHalfhandleFootPairChart
open NativeArcNormalLift ManifoldArcRealization ActualWholeHalfhandleAmbientFeet

variable {E H X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  [TopologicalSpace X] [ChartedSpace H X]

/-- Straighten the actual height of any selected native chart on one genuine
open neighborhood of its complete old foot. The physical chart is composed
with the true inverse, fixes the old foot pointwise, and retains every old
transverse and native clock label. Its retained side follows from an actual
open comparison neighborhood, rather than being supplied as a chart law. -/
theorem exists_open_height_pair_chart
    (φ : PartialDiffeomorph arcEndModel J ArcEndParameters X ∞)
    (g : X → ℝ) (retained : Set X)
    (hg : ContMDiffOn arcEndModel 𝓘(ℝ, ℝ) ∞ (fun z => g (φ z)) φ.source)
    (r : ℝ) (hr : 0 ≤ r) (c a d : ℝ) (hd : d ≠ 0)
    (hfoot : ∀ y : FootParameters r, footAmbient c y ∈ φ.source)
    (hheight : ∀ y : FootParameters r, g (φ (footAmbient c y)) = a)
    (hderiv : ∀ y : FootParameters r,
      timeDerivative (fun z => g (φ z)) (footAmbient c y) = d)
    (V : Set X) (hV : IsOpen V)
    (hanchor : ∀ y : FootParameters r, φ (footAmbient c y) ∈ V)
    (hret : ∀ x ∈ V, x ∈ retained ↔ a ≤ g x) :
    ∃ Θ : PartialDiffeomorph arcEndModel arcEndModel ArcEndParameters ArcEndParameters ∞,
      ∃ Ψ : PartialDiffeomorph arcEndModel J ArcEndParameters X ∞,
        Θ.source ⊆ φ.source ∧
        (∀ z, Θ z = timeChange (normalizedHeight (fun w => g (φ w)) c a d) z) ∧
        Ψ = Θ.symm.trans φ ∧
        (∀ y : FootParameters r,
          footAmbient c y ∈ Ψ.source ∧
          Ψ (footAmbient c y) = φ (footAmbient c y) ∧
          φ (footAmbient c y) ∈ Ψ.target) ∧
        (∀ z ∈ Ψ.source, (Θ.symm z).1.2 = z.1.2 ∧ (Θ.symm z).2 = z.2) ∧
        (∀ z ∈ Ψ.source, g (Ψ z) = a + d * (z.1.1 - c)) ∧
        (∀ z ∈ Ψ.source, Ψ z ∈ retained ↔ 0 ≤ d * (z.1.1 - c)) := by
  let O : Set ArcEndParameters := φ.source ∩ φ ⁻¹' V
  have hO : IsOpen O :=
    φ.contMDiffOn.continuousOn.isOpen_inter_preimage φ.open_source hV
  obtain ⟨Θ, hΘfoot, hΘO, hΘ⟩ := exists_compact_foot_straightening hO
    (hg.mono inter_subset_left) r hr c a d hd
    (fun y => ⟨hfoot y, hanchor y⟩) hheight hderiv
  let Ψ : PartialDiffeomorph arcEndModel J ArcEndParameters X ∞ := Θ.symm.trans φ
  have hinversefoot (y : FootParameters r) : Θ.symm (footAmbient c y) = footAmbient c y := by
    have hi := Θ.left_inv (hΘfoot y).1
    rwa [(hΘfoot y).2] at hi
  have hΨfoot (y : FootParameters r) : footAmbient c y ∈ Ψ.source := by
    change footAmbient c y ∈ Θ.target ∧ Θ.symm (footAmbient c y) ∈ φ.source
    constructor
    · rw [← (hΘfoot y).2]
      exact Θ.map_source (hΘfoot y).1
    · rw [hinversefoot y]
      exact hfoot y
  have hΨfix (y : FootParameters r) : Ψ (footAmbient c y) = φ (footAmbient c y) := by
    change φ (Θ.symm (footAmbient c y)) = φ (footAmbient c y)
    rw [hinversefoot y]
  have hΨheight (z : ArcEndParameters) (hz : z ∈ Ψ.source) :
      g (Ψ z) = a + d * (z.1.1 - c) := by
    have hi := Θ.right_inv hz.1
    rw [hΘ] at hi
    have ht := congrArg (fun w : ArcEndParameters => w.1.1) hi
    change c + (g (φ (Θ.symm z)) - a) / d = z.1.1 at ht
    have hratio : (g (φ (Θ.symm z)) - a) / d = z.1.1 - c := by linarith
    have hmul := (div_eq_iff hd).mp hratio
    change g (φ (Θ.symm z)) = a + d * (z.1.1 - c)
    calc
      g (φ (Θ.symm z)) = a + (z.1.1 - c) * d := by linarith [hmul]
      _ = a + d * (z.1.1 - c) := by ring
  refine ⟨Θ, Ψ, fun z hz => (hΘO hz).1, hΘ, rfl, ?_, ?_, hΨheight, ?_⟩
  · intro y
    refine ⟨hΨfoot y, hΨfix y, ?_⟩
    rw [← hΨfix y]
    exact Ψ.map_source (hΨfoot y)
  · intro z hz
    exact straightening_inverse_labels Θ hΘ z hz.1
  · intro z hz
    have hzV : Ψ z ∈ V := (hΘO (Θ.map_target hz.1)).2
    rw [hret _ hzV, hΨheight z hz]
    constructor <;> intro h <;> linarith

end Poincare4D.ActualOpenHalfhandleFootPairChart
