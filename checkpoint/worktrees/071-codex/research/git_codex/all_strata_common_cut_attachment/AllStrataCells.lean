import AllStrataCutFamily

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff
namespace Poincare4D.AllStrataCommonCut
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Handle
open DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.ManifoldCellAttachment
open ProperCobordism ProperJointHandles ProperMorseSlabCrossing ProperMorseHandleAttachment
open HCCommonEndCutContract CommonEndCutProducer
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
attribute [local instance] CappedBoundary.cappedChartedSpace TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {g : CappedCylinder (U : Set P) → ℝ}
  {f₀ : P → ℝ} {f₁ : U → ℝ} {u v c ε : ℝ}
  {N : Set (CappedCylinder (U : Set P))}

abbrev cellSpace (F : JointFamily U g f₀ f₁ u v N) (c : ℝ) : Index F c → Type
  | .inl p => StandardHandle (F.interior.k p.val) (5-F.interior.k p.val)
  | .inr (.inl p) => BottomCell F c p
  | .inr (.inr p) => TopCell F c p

instance cellTopology (F : JointFamily U g f₀ f₁ u v N) (c : ℝ) :
    (i : Index F c) → TopologicalSpace (cellSpace F c i)
  | .inl p => inferInstanceAs (TopologicalSpace (StandardHandle (F.interior.k p.val) (5-F.interior.k p.val)))
  | .inr (.inl p) => inferInstanceAs (TopologicalSpace (BottomCell F c p))
  | .inr (.inr p) => inferInstanceAs (TopologicalSpace (TopCell F c p))

instance cellCompact (F : JointFamily U g f₀ f₁ u v N) (c : ℝ) :
    (i : Index F c) → CompactSpace (cellSpace F c i)
  | .inl _ => inferInstance
  | .inr (.inl _) => inferInstance
  | .inr (.inr _) => inferInstance

instance cellT2 (F : JointFamily U g f₀ f₁ u v N) (c : ℝ) :
    (i : Index F c) → T2Space (cellSpace F c i)
  | .inl _ => inferInstance
  | .inr (.inl _) => inferInstance
  | .inr (.inr _) => inferInstance

def oldMap (F : JointFamily U g f₀ f₁ u v N) (c : ℝ) :
    (i : Index F c) → cellSpace F c i → CappedCylinder (U : Set P)
  | .inl p => closedHandle (F.interior.D p.val)
  | .inr (.inl p) => bottomHalf U (closedHandle (F.bottom.D p.val)) (F.bottom.e p.val)
  | .inr (.inr p) => topHalf U (closedHandle (F.top.D p.val)) (F.top.e p.val)

def onFace (F : JointFamily U g f₀ f₁ u v N) (c : ℝ) :
    (i : Index F c) → cellSpace F c i → Prop
  | .inl p, q => ‖(q.1 : EuclideanSpace ℝ (Fin (F.interior.k p.val)))‖=1
  | .inr (.inl p), q => ‖(q.1.1 : EuclideanSpace ℝ (Fin (F.bottom.k p.val)))‖=1
  | .inr (.inr p), q => ‖(q.1.1 : EuclideanSpace ℝ (Fin (F.top.k p.val)))‖=1

namespace CutFamily
variable {F : JointFamily U g f₀ f₁ u v N}
variable (T : CutFamily F c ε)

def reparam : (i : Index F c) → cellSpace F c i → cellSpace F c i
  | .inl p => interiorParameters (T.d (.inl p))
  | .inr (.inl p) => parameters (T.d (.inr (.inl p)))
  | .inr (.inr p) => parameters (T.d (.inr (.inr p)))

def cellMap (i : Index F c) : cellSpace F c i → CappedCylinder (U:Set P) :=
  oldMap F c i ∘ T.reparam i

theorem reparam_embedding (i : Index F c) : IsClosedEmbedding (T.reparam i) := by
  rcases i with p | (p | p)
  · exact isClosedEmbedding_interiorParameters _
  · exact isClosedEmbedding_parameters _
  · exact isClosedEmbedding_parameters _

theorem cellMap_embedding (i : Index F c) : IsClosedEmbedding (T.cellMap i) := by
  apply IsClosedEmbedding.comp _ (T.reparam_embedding i)
  rcases i with p | (p | p)
  · exact F.interior.embedding p.val
  · exact F.bottom.embedding p.val
  · exact F.top.embedding p.val

theorem cellMap_mem_old (i : Index F c) (q : cellSpace F c i) :
    T.cellMap i q ∈ range (oldMap F c i) := ⟨T.reparam i q, rfl⟩

theorem cellMap_lower_iff (i : Index F c) (q : cellSpace F c i) :
    g (T.cellMap i q) ≤ c-T.δ ↔ onFace F c i q := by
  rcases i with p | (p | p)
  · change g (closedHandle (F.interior.D p.val)
      (interiorParameters (T.d (.inl p)) q)) ≤ c-T.δ ↔ _
    simpa only [p.property, T.δ_eq, onFace, oldExtent] using interiorParameters_lower_iff
      (F.interior.D p.val) _ (T.E_eq (.inl p)) (T.R_eq (.inl p)) (T.e_eq (.inl p)) q
  · change g (bottomHalf U (closedHandle (F.bottom.D p.val)) (F.bottom.e p.val)
      (parameters (T.d (.inr (.inl p))) q)) ≤ c-T.δ ↔ _
    rw [F.bottom.value]
    simpa only [p.property, T.δ_eq, onFace, oldExtent] using parameters_lower_iff
      (F.bottom.D p.val) _ _ (T.E_eq _) (T.R_eq _) (T.e_eq _) q
  · change g (topHalf U (closedHandle (F.top.D p.val)) (F.top.e p.val)
      (parameters (T.d (.inr (.inr p))) q)) ≤ c-T.δ ↔ _
    rw [F.top.value]
    simpa only [p.property, T.δ_eq, onFace, oldExtent] using parameters_lower_iff
      (F.top.D p.val) _ _ (T.E_eq _) (T.R_eq _) (T.e_eq _) q

theorem cellMap_band (i : Index F c) (q : cellSpace F c i) :
    g (T.cellMap i q) ∈ Ioo (c-ε) (c+ε) := by
  have hd (i : Index F c) : (T.d i).δ < ε := by rw [T.δ_eq]; exact T.δ_small
  rcases i with p | (p | p)
  · change g (closedHandle (F.interior.D p.val)
      (interiorParameters (T.d (.inl p)) q)) ∈ _
    simpa only [p.property, onFace, oldExtent] using interiorParameters_band
      (F.interior.D p.val) _ (T.E_eq (.inl p)) (T.R_eq (.inl p)) (T.e_eq (.inl p))
      ε (hd (.inl p)) (T.band_bound _) q
  · change g (bottomHalf U (closedHandle (F.bottom.D p.val)) (F.bottom.e p.val)
      (parameters (T.d (.inr (.inl p))) q)) ∈ _
    rw [F.bottom.value]
    simpa only [p.property, onFace, oldExtent] using parameters_band
      (F.bottom.D p.val) _ _ (T.E_eq _) (T.R_eq _) (T.e_eq _)
      ε (hd (.inr (.inl p))) (T.band_bound _) q
  · change g (topHalf U (closedHandle (F.top.D p.val)) (F.top.e p.val)
      (parameters (T.d (.inr (.inr p))) q)) ∈ _
    rw [F.top.value]
    simpa only [p.property, onFace, oldExtent] using parameters_band
      (F.top.D p.val) _ _ (T.E_eq _) (T.R_eq _) (T.e_eq _)
      ε (hd (.inr (.inr p))) (T.band_bound _) q

end CutFamily
#print axioms CutFamily.cellMap_lower_iff
end Poincare4D.AllStrataCommonCut
