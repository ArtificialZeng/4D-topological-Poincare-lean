import EmptySpatialInitialization

noncomputable section
set_option autoImplicit false
open Set Topology Poincare4D LashofFormalSpatialGerms
open scoped Simplicial ContinuousMap
open LashofRegularGermSSet (Parameter)

-- Compile the precise original Euclidean4 target and original M topology.
example {M : Type} [TopologicalSpace M] [T2Space M]
    [TopologicalSpace.MetrizableSpace M] [ChartedSpace Euclidean4 M]
    (φ : FormalRepresentative (E := Euclidean4) (Parameter ⦋0⦌) M Euclidean4 univ) :
    ∃ (f₀ : LashofRegularGerms.Representative (Parameter ⦋0⦌) M Euclidean4 ∅)
      (H₀ : FormalRepresentative (E := Euclidean4) unitInterval M Euclidean4 ∅),
      f₀.domain = ⊥ ∧ H₀.domain = ⊥ ∧
      germ (H₀.reparam (ContinuousMap.const (Parameter ⦋0⦌) (0 : unitInterval))) =
        germ (regularDifferentialRepresentative (E := Euclidean4) f₀) ∧
      germ (H₀.reparam (ContinuousMap.const (Parameter ⦋0⦌) (1 : unitInterval))) =
        germ (restrictRepresentative (empty_subset univ) φ) :=
  LashofEmptySpatialInitialization.exists_empty_spatial_initialization φ
