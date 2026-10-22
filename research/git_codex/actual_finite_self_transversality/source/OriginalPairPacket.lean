import FiniteSelfTransversalityTarget
import FinitePatchPrefixEquations
import FinitePatchFamilyFinal

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
open Set Function Filter Metric Topology
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualFiniteSelfTransversality
open ManifoldRelativeImmersion ManifoldRelativeCompletion ActualImmersionSelfPairs
open ActualRelativePairCover FiniteNativePatchFamily
open CoreReembedding.WhitneyGeneralPosition
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]

/-- Reindex the EXISTING genuine cover of all original compact self-pairs by
one finite parameter type. No new local chart or cover construction occurs. -/
theorem exists_indexed_original_pair_data
    (d : ℂ → X) (hd : ContMDiff IPlane JFour ∞ d)
    (S U : Set ℂ) (hS : IsCompact S) (hU : IsOpen U)
    (himm : ∀ z∈S, Injective (mfderiv IPlane JFour d z))
    (hinterior : ∀ z∈S, JFour.IsInteriorPoint (d z))
    (hprotected : InjOn d (S \ U)) :
    ∃ (n : ℕ) (center : Fin n → ℂ × ℂ)
      (data : ∀ i, PairCoverData d U (center i)),
      (∀ i, center i∈selfPairs d S) ∧
      selfPairs d S ⊆ ⋃ i, interior (data i).pairCore := by
  classical
  have hc := selfPairs_compact d hd S hS himm hinterior
  obtain ⟨t,data,hcover⟩ := finite_relative_pair_cover d hd S U hU hinterior hprotected
    (selfPairs d S) hc (fun p hp => ⟨hp.1,hp.2.1⟩) (fun p hp => hp.2.2.1)
  let T := {i : coincidences d (selfPairs d S) // i∈t}
  let E : T ≃ Fin (Fintype.card T) := Fintype.equivFin T
  let center : Fin (Fintype.card T) → ℂ × ℂ := fun i => (E.symm i).val.val
  let a : ∀ i, PairCoverData d U (center i) := fun i => data (E.symm i).val
  refine ⟨Fintype.card T,center,a,?_,?_⟩
  · intro i
    exact (E.symm i).val.property.1
  · intro p hp
    obtain ⟨i,hi,hpA⟩ := mem_iUnion₂.mp (hcover ⟨hp,hp.2.2.2⟩)
    refine mem_iUnion.mpr ⟨E ⟨i,hi⟩,?_⟩
    change p∈interior (data (E.symm (E ⟨i,hi⟩)).val).pairCore
    rw [E.symm_apply_apply]
    exact hpA

/-- The compact residual is chosen only AFTER a uniform separation radius
for the whole finite master family has been supplied. -/
def residualPairRegion {n : ℕ} (S : Set ℂ) (ε : ℝ)
    (A : Fin n → Set (ℂ × ℂ)) : Set (ℂ × ℂ) :=
  ((S ×ˢ S) ∩ {p : ℂ × ℂ | ε≤dist p.1 p.2}) \ ⋃ i, interior (A i)

theorem residualPairRegion_compact {n : ℕ} (S : Set ℂ) (hS : IsCompact S)
    (ε : ℝ) (A : Fin n → Set (ℂ × ℂ)) : IsCompact (residualPairRegion S ε A) := by
  exact ((hS.prod hS).inter_right
    (isClosed_le continuous_const (continuous_fst.dist continuous_snd))).diff
      (isOpen_iUnion (fun _=>isOpen_interior))

omit [TopologicalSpace X] [T2Space X] [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X] in
/-- Because ALL original zeros were covered, the initial residual is
coincidence-free at any subsequently derived positive radius. -/
theorem original_residual_no_coincidences {n : ℕ}
    (d : ℂ → X) (S : Set ℂ) (A : Fin n → Set (ℂ × ℂ))
    (hcover : selfPairs d S ⊆ ⋃ i, interior (A i))
    (ε : ℝ) (hε : 0<ε) :
    ∀ p∈residualPairRegion S ε A, d p.1≠d p.2 := by
  intro p hp heq
  have hne : p.1≠p.2 := by
    intro h
    have hdist := hp.1.2
    change ε≤dist p.1 p.2 at hdist
    rw [h,dist_self] at hdist
    exact (not_le_of_gt hε) hdist
  exact hp.2 (hcover ⟨hp.1.1.1,hp.1.1.2,hne,heq⟩)
end Poincare4D.ActualFiniteSelfTransversality
