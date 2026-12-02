import B2SAtlasTarget

noncomputable section
open Set Function Filter Topology
open scoped Manifold ContDiff

namespace Poincare4D.B2S.AtlasBridge
open ManifoldRelativeImmersion (JFour)
open DifferentialGeometry.Topology.PartialDiffeomorph (extendedChart restrict)

def coordinates : E4 ≃L[ℝ] R4 :=
  ContinuousLinearEquiv.ofFinrankEq (by
    rw [Module.finrank_prod, Complex.finrank_real_complex, finrank_euclideanSpace_fin])

/-- The Euclidean-coordinate change, translated by a prescribed vector. -/
private def translatedCoordinates (b : R4) : E4 ≃ₘ[ℝ] R4 where
  toFun v := coordinates v + b
  invFun w := coordinates.symm (w - b)
  left_inv v := by simp
  right_inv w := by simp
  contMDiff_toFun := (coordinates.contDiff.add contDiff_const).contMDiff
  contMDiff_invFun := (coordinates.symm.contDiff.comp (contDiff_id.sub contDiff_const)).contMDiff

variable {L : Type} [TopologicalSpace L] [ChartedSpace E4 L] [IsManifold I4 ∞ L]

def shift (x : L) : R4 :=
  (1 - coordinates (extChartAt I4 x x) 0) • EuclideanSpace.single 0 1

def translatedChart (x : L) : PartialDiffeomorph I4 𝓘(ℝ,R4) L R4 ∞ :=
  (extendedChart (I := I4) x).trans (translatedCoordinates (shift x)).toPartialDiffeomorph

theorem translatedChart_apply (x y : L) :
    translatedChart x y = coordinates (extChartAt I4 x y) + shift x := rfl

private def positiveCoordinates : Set R4 := {v | 0 < v 0}

private theorem positiveCoordinates_open : IsOpen positiveCoordinates :=
  isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).continuous

/-- Restrict the actual translated chart to the positive-height part of its image. -/
def positiveChart (x : L) : PartialDiffeomorph I4 𝓘(ℝ,R4) L R4 ∞ :=
  (restrict (translatedChart x).symm positiveCoordinates positiveCoordinates_open).symm

theorem positiveChart_source (x : L) :
    (positiveChart x).source = (translatedChart x).source ∩ {y | 0 < translatedChart x y 0} := rfl

theorem positiveChart_target (x : L) :
    (positiveChart x).target = (translatedChart x).target ∩ {v : R4 | 0 < v 0} := rfl

theorem positiveChart_apply (x y : L) :
    positiveChart x y = coordinates (extChartAt I4 x y) + shift x := rfl

theorem positiveChart_center (x : L) : positiveChart x x 0 = 1 := by
  rw [positiveChart_apply]
  simp [shift]

theorem center_mem_positiveChart (x : L) : x ∈ (positiveChart x).source := by
  have h : x ∈ (extChartAt I4 x).source := mem_extChartAt_source x
  refine ⟨⟨h, mem_univ _⟩, ?_⟩
  change 0 < positiveChart x x 0
  rw [positiveChart_center]
  exact zero_lt_one

theorem positiveChart_target_range (x : L) :
    (positiveChart x).target ⊆ range JFour := by
  rw [model_read, range_modelWithCornersEuclideanHalfSpace]
  intro v hv
  exact (show 0 < v 0 from hv.2).le

private theorem halfRead (x : L) {y : L} (hy : y ∈ (positiveChart x).source) :
    (JFour.symm (positiveChart x y)).val = positiveChart x y :=
  JFour.right_inv (positiveChart_target_range x ((positiveChart x).toPartialEquiv.map_source hy))

/-- The new chart on the same space. Its target is the preimage under the model inclusion. -/
def halfChart (x : L) : OpenPartialHomeomorph L H4 where
  toFun := JFour.symm ∘ positiveChart x
  invFun := (positiveChart x).symm ∘ Subtype.val
  source := (positiveChart x).source
  target := Subtype.val ⁻¹' (positiveChart x).target
  map_source' y hy := by
    change (JFour.symm (positiveChart x y)).val ∈ (positiveChart x).target
    rw [halfRead x hy]
    exact (positiveChart x).toPartialEquiv.map_source hy
  map_target' q hq := (positiveChart x).toPartialEquiv.map_target hq
  left_inv' y hy := by
    change (positiveChart x).symm (JFour.symm (positiveChart x y)).val = y
    rw [halfRead x hy]
    exact (positiveChart x).toPartialEquiv.left_inv hy
  right_inv' q hq := by
    apply JFour.injective
    change (JFour.symm (positiveChart x ((positiveChart x).symm q.val))).val = q.val
    have hq' : q.val ∈ (positiveChart x).target := hq
    exact (congrArg (fun v : R4 => (JFour.symm v).val)
      ((positiveChart x).toPartialEquiv.right_inv hq')).trans
      (JFour.right_inv (positiveChart_target_range x hq'))
  open_source := (positiveChart x).open_source
  open_target := (positiveChart x).open_target.preimage continuous_subtype_val
  continuousOn_toFun := JFour.continuous_symm.comp_continuousOn
    (positiveChart x).contMDiffOn_toFun.continuousOn
  continuousOn_invFun := (positiveChart x).contMDiffOn_invFun.continuousOn.comp
    continuous_subtype_val.continuousOn (fun _ hq => hq)

theorem halfChart_source (x : L) : (halfChart x).source = (positiveChart x).source := rfl

theorem halfChart_target (x : L) :
    (halfChart x).target = Subtype.val ⁻¹' (positiveChart x).target := rfl

theorem halfChart_read (x : L) {y : L} (hy : y ∈ (positiveChart x).source) :
    JFour (halfChart x y) = positiveChart x y := halfRead x hy

theorem halfChart_inverse (x : L) (p : H4) :
    (halfChart x).symm p = (positiveChart x).symm p.val := rfl

end Poincare4D.B2S.AtlasBridge
