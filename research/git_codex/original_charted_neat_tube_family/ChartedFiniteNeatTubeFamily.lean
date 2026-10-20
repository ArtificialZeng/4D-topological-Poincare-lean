import OriginalFiniteNeatTubeFamily
import NeatTubeAmbientChart

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open Set Function Topology
open scoped Manifold ContDiff

namespace Poincare4D.OriginalChartedNeatTubeFamily
open ManifoldArcRealization RegularEmbeddedArcTube ActualOriginalDisjointEndTubes
  ActualOriginalTransverseEndTubes ActualRetainedTubePieces ActualOriginalNeatTube
  OriginalFiniteNeatTubeFamily NeatTubeAmbientChart

variable {M : Type} [TopologicalSpace M] [ChartedSpace Euclidean4 M]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ M] [T2Space M]

/-- An actual disjoint whole neat family, together with ONE ambient chart
around EACH whole closed tube. The charts describe the actual tube maps. -/
structure ChartedFiniteNeatTubeFamily {f : M → ℝ} {a : ℝ} {n : ℕ} {D S : Set M}
    {p q : Fin n → M} {γ : Fin n → ℝ → M} {V : Fin n → Set M}
    {T : ∀ i, RegularArcTube D (p i) (q i)}
    {B : TransverseTubeFamily f a D p q γ V T} (C : RetainedTubeFamily B S) where
  family : FiniteNeatTubeFamily C
  charts : ∀ _x : Σ i : Fin n, Fin (C.pieces i).count,
    PartialDiffeomorph ArcModel 𝓘(ℝ,Euclidean4) ArcParameters M ∞
  source : ∀ (x : Σ i : Fin n, Fin (C.pieces i).count)
    (z : ClosedArcTubeDomain (family.tubes x).radius),
    ((z.1:ℝ),(z.2:Fin 3 → ℝ)) ∈ (charts x).source
  chart_map : ∀ (x : Σ i : Fin n, Fin (C.pieces i).count)
    (z : ClosedArcTubeDomain (family.tubes x).radius),
    (family.tubes x).map z = charts x ((z.1:ℝ),(z.2:Fin 3 → ℝ))

/-- The real whole-chart construction only shrinks existing radii. All
protected regions and all disjoint whole images remain valid. -/
theorem exists_charted_finite_neat_tube_family
    {f : M → ℝ} {a : ℝ} {n : ℕ} {D S : Set M}
    {p q : Fin n → M} {γ : Fin n → ℝ → M} {V : Fin n → Set M}
    {T : ∀ i, RegularArcTube D (p i) (q i)}
    {B : TransverseTubeFamily f a D p q γ V T} {C : RetainedTubeFamily B S}
    (F : FiniteNeatTubeFamily C) : Nonempty (ChartedFiniteNeatTubeFamily C) := by
  classical
  have hex (x : Σ i : Fin n, Fin (C.pieces i).count) := exists_charted_neat_tube (F.tubes x)
  choose N _hcorr _hradius hsub A hsource hmap using hex
  let F' : FiniteNeatTubeFamily C :=
    { F with
      tubes := N
      ranges := fun x => (hsub x).trans (F.ranges x)
      disjoint := fun x y hxy => (F.disjoint hxy).mono (hsub x) (hsub y) }
  exact ⟨⟨F',A,hsource,hmap⟩⟩

end Poincare4D.OriginalChartedNeatTubeFamily
