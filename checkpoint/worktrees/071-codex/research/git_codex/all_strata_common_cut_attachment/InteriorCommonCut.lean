import SharedCommonCut

noncomputable section
set_option autoImplicit false
open Set Function Topology
open scoped Manifold ContDiff
namespace Poincare4D.AllStrataCommonCut
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Handle
open DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.Morse.ManifoldCellAttachment
open ProperMorseHandleAttachment ProperMorseSlabCrossing CommonEndCutProducer

variable {n k : ℕ} {hk : k≤n} {c : ℝ}
  {H X : Type*} [TopologicalSpace H] [TopologicalSpace X] [ChartedSpace H X]
  {I : ModelWithCorners ℝ (MorseModel n) H} {f : X→ℝ}

def interiorParameters (d : CutData) (q : StandardHandle k (n-k)) :
    StandardHandle k (n-k) := (parameters d (q,0)).1

theorem interiorParameters_injective (d : CutData) :
    Injective (interiorParameters (n:=n) (k:=k) d) := by
  intro p q h
  have ht (q : StandardHandle k (n-k)) : (parameters d (q,0)).2=0 :=
    (parameters_zero_time_iff d (q,0)).mpr rfl
  exact congrArg Prod.fst ((isClosedEmbedding_parameters d).injective
    (Prod.ext h ((ht p).trans (ht q).symm)))

theorem isClosedEmbedding_interiorParameters (d : CutData) :
    IsClosedEmbedding (interiorParameters (n:=n) (k:=k) d) := by
  exact (continuous_fst.comp ((continuous_parameters d).comp
    (continuous_id.prodMk continuous_const))).isClosedEmbedding
      (interiorParameters_injective d)

theorem interiorParameters_value (D : MorseChart n k hk c I f)
    (d : CutData) (hE : d.E=handleHeight D) (hR : d.R=handleRadius D)
    (he : d.e=1) (q : StandardHandle k (n-k)) :
    f (closedHandle D (interiorParameters d q)) =
      c-d.δ+(d.δ+d.R^2*‖d.s • (q.2:EuclideanSpace ℝ (Fin (n-k)))‖^2/2)*
        (1-‖(q.1:EuclideanSpace ℝ (Fin k))‖^2) := by
  simpa [interiorParameters, parameters] using
    parameters_value D (1:unitInterval) d hE hR he (q,0)

theorem interiorParameters_lower_iff (D : MorseChart n k hk c I f)
    (d : CutData) (hE : d.E=handleHeight D) (hR : d.R=handleRadius D)
    (he : d.e=1) (q : StandardHandle k (n-k)) :
    f (closedHandle D (interiorParameters d q)) ≤ c-d.δ ↔
      ‖(q.1:EuclideanSpace ℝ (Fin k))‖=1 := by
  simpa [interiorParameters, parameters] using
    parameters_lower_iff D (1:unitInterval) d hE hR he (q,0)

theorem interiorParameters_band (D : MorseChart n k hk c I f)
    (d : CutData) (hE : d.E=handleHeight D) (hR : d.R=handleRadius D)
    (he : d.e=1) (ε : ℝ) (hδ : d.δ<ε) (hs : d.R^2*d.s^2+d.e*d.s<ε)
    (q : StandardHandle k (n-k)) :
    f (closedHandle D (interiorParameters d q)) ∈ Ioo (c-ε) (c+ε) := by
  simpa [interiorParameters, parameters] using
    parameters_band D (1:unitInterval) d hE hR he ε hδ hs (q,0)

theorem interiorParameters_origin (d : CutData) :
    interiorParameters d (origin k (n-k)).1 = (origin k (n-k)).1 :=
  congrArg Prod.fst (parameters_origin d)

#print axioms interiorParameters_value
#print axioms isClosedEmbedding_interiorParameters
end Poincare4D.AllStrataCommonCut
