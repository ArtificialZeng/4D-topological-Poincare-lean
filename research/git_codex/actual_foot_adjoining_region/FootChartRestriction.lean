import ActualOpenHalfhandleFootPairChart
import ActualWholeHalfhandleAmbientFeet

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
open Set Function Topology
open scoped Manifold ContDiff

namespace Poincare4D.ActualFootAdjoiningRegion
open NativeArcNormalLift ActualWholeHalfhandleAmbientFeet ActualOpenHalfhandleFootPairChart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  {X : Type*} [TopologicalSpace X] [ChartedSpace H X]
  {old : PartialDiffeomorph arcEndModel J ArcEndParameters X ∞}
  {A : Set X} {r c : ℝ}

theorem chart_source_injective
    (φ : PartialDiffeomorph arcEndModel J ArcEndParameters X ∞)
    {x y : ArcEndParameters} (hx : x ∈ φ.source) (hy : y ∈ φ.source)
    (he : φ x = φ y) : x=y := by
  calc
    x = φ.symm (φ x) := (φ.left_inv hx).symm
    _ = φ.symm (φ y) := congrArg φ.symm he
    _ = y := φ.left_inv hy

theorem inverse_foot (B : OpenFootPairChart old A r c)
    (hfoot : ∀ y : FootParameters r, footAmbient c y ∈ old.source)
    (y : FootParameters r) :
    B.coordinates.symm (footAmbient c y)=footAmbient c y := by
  have hz : footAmbient c y ∈ (B.coordinates.symm.trans old).source := by
    rw [←B.chart_eq]
    exact (B.whole_foot y).1
  have he := (B.whole_foot y).2.1
  rw [B.chart_eq] at he
  exact chart_source_injective old hz.2 (hfoot y) he

/-- Source restriction is imposed on the OLD time coordinate, not on its
straightened value. The actual inverse and the complete old foot survive. -/
theorem exists_restricted_foot_pair
    (B : OpenFootPairChart old A r c)
    (hfoot : ∀ y : FootParameters r, footAmbient c y ∈ old.source)
    (η : ℝ) (hη : 0<η) :
    ∃ B' : OpenFootPairChart old A r c,
      (∀ z ∈ B'.chart.source,
        |(B'.coordinates.symm z).1.1-c|<η) := by
  let O : Set ArcEndParameters := {z | |z.1.1-c|<η}
  have hO : IsOpen O := isOpen_lt (by fun_prop) continuous_const
  let Θ := DifferentialGeometry.Topology.PartialDiffeomorph.restrict B.coordinates O hO
  let Ψ := Θ.symm.trans old
  have hInv (y : FootParameters r) : Θ.symm (footAmbient c y)=footAmbient c y :=
    inverse_foot B hfoot y
  have hΘfoot (y : FootParameters r) : footAmbient c y ∈ Θ.target := by
    change footAmbient c y ∈ B.coordinates.target ∧
      B.coordinates.symm (footAmbient c y) ∈ O
    constructor
    · have hz : footAmbient c y ∈ (B.coordinates.symm.trans old).source := by
        rw [←B.chart_eq]
        exact (B.whole_foot y).1
      exact hz.1
    · rw [inverse_foot B hfoot]
      change |c-c|<η
      simpa using hη
  have hsource (z : ArcEndParameters) (hz : z ∈ Ψ.source) : z ∈ B.chart.source := by
    rw [B.chart_eq]
    exact ⟨hz.1.1,hz.2⟩
  refine ⟨{
    coordinates := Θ
    chart := Ψ
    source_old := fun z hz => B.source_old hz.1
    chart_eq := rfl
    forward_labels := B.forward_labels
    inverse_labels := fun z hz => B.inverse_labels z hz.1
    whole_foot := ?_
    retained_iff := by
      intro z hz
      have hh := B.retained_iff z (hsource z hz)
      rw [B.chart_eq] at hh
      exact hh }, ?_⟩
  · intro y
    have hs : footAmbient c y ∈ Ψ.source :=
      ⟨hΘfoot y, by
        change Θ.symm (footAmbient c y) ∈ old.source
        rw [hInv]
        exact hfoot y⟩
    refine ⟨hs,?_,?_⟩
    · change old (Θ.symm (footAmbient c y))=old (footAmbient c y)
      rw [hInv]
    · have he : Ψ (footAmbient c y)=old (footAmbient c y) := by
        change old (Θ.symm (footAmbient c y))=old (footAmbient c y)
        rw [hInv]
      rw [←he]
      exact Ψ.map_source hs
  · intro z hz
    exact hz.1.2

end Poincare4D.ActualFootAdjoiningRegion
