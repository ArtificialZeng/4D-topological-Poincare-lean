import Submission.P4D.Port436
import Submission.P4D.RegularBoundaryGermRepresentatives
import Submission.P4D.DiskPointCompression

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


/-! Geometric boundary data on the original disk have a genuine simplex
extension up to a boundary homotopy stationary as a point germ. Exact boundary
RLP is a further relative-homotopy extension step, not a premise here. -/
noncomputable section
set_option autoImplicit false
open Set Metric Topology
open scoped ContinuousMap
open LashofHandleContract (RegularFamily AgreeNear)
open LashofRegularGerms LashofSimplexHornPair LashofHornFaceCoordinates
open LashofHornGermRepresentatives LashofLocalGermRestriction
open LashofRegularBoundaryPasting

namespace LashofRegularDiskBoundary

variable {E Q : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [ProperSpace E] [TopologicalSpace Q]

def atTime {P : Type*} [TopologicalSpace P] (t : unitInterval) : C(P,P × unitInterval) :=
  ⟨fun p => (p,t),continuous_id.prodMk continuous_const⟩

omit [NormedSpace ℝ E] [ProperSpace E] in
theorem origin_subset_disk : ({0} : Set E) ⊆ closedBall 0 1 := by
  intro x hx
  rw [mem_singleton_iff.mp hx]
  exact mem_closedBall_self (by norm_num)

/-- From the original full boundary square, construct an actual disk germ on
the simplex and an actual homotopy from all prescribed boundary faces to its
boundary. The whole homotopy is stationary after restriction to the original
point germ. No RLP, filler, or inverse is assumed. -/
theorem exists_boundary_homotopy_filler (m : ℕ)
    (f : Fin (m+2) → Germ (Face m) E Q (closedBall 0 1))
    (hcompat : ∀ (a : Fin (m+2)) (b : Fin (m+1)),
      reparam (f a) (cofaceMap b) =
        reparam (f (a.succAbove b)) (cofaceMap (b.predAbove a)))
    (g : Germ (Simplex m) E Q ({0} : Set E))
    (hbase : ∀ j : Fin (m+2),
      restrict origin_subset_disk (f j) = reparam g (cofaceMap j)) :
    ∃ (G : Germ (Simplex m) E Q (closedBall 0 1))
      (H : Germ (Boundary m × unitInterval) E Q (closedBall 0 1)),
      restrict origin_subset_disk G = g ∧
      (∀ j, reparam (reparam H (atTime 0)) (faceInBoundary j) = f j) ∧
      reparam H (atTime 1) = reparam G (boundaryInclusion m) ∧
      restrict origin_subset_disk H =
        reparam (reparam g (boundaryInclusion m))
          (ContinuousMap.fst : C(Boundary m × unitInterval,Boundary m)) := by
  obtain ⟨V,hDV,F,U,h0U,B,hF,hB,hagree⟩ :=
    exists_boundary_comparison_representatives m origin_subset_disk f hcompat g hbase
  obtain ⟨N,hDN,hNV,e,heN,G,H,hG,hzero,hone,hHF,hGB⟩ :=
    LashofDiskPointCompression.exists_disk_point_comparison V U hDV
      (h0U (mem_singleton 0)) F B (boundaryInclusion m) hagree
  let Gg := germ (ofFamily N hDN G)
  let Hg := germ (ofFamily N hDN H)
  have hGg : restrict origin_subset_disk Gg = g := by
    have h : restrict origin_subset_disk Gg = germ (ofFamily U h0U B) :=
      (germ_eq_iff _ _).mpr hGB
    exact h.trans hB
  have hzero' : reparam Hg (atTime 0) = germ (ofFamily V hDV F) :=
    (germ_eq_iff _ _).mpr ⟨N,hDN,le_rfl,hNV,hzero⟩
  have hone' : reparam Hg (atTime 1) = reparam Gg (boundaryInclusion m) :=
    (germ_eq_iff _ _).mpr ⟨N,hDN,le_rfl,le_rfl,hone⟩
  have hFpoint : restrict origin_subset_disk (germ (ofFamily V hDV F)) =
      reparam g (boundaryInclusion m) := by
    rw [← hB]
    exact (germ_eq_iff _ _).mpr hagree
  have hHpoint : restrict origin_subset_disk Hg =
      reparam (restrict origin_subset_disk (germ (ofFamily V hDV F)))
        (ContinuousMap.fst : C(Boundary m × unitInterval,Boundary m)) :=
    (germ_eq_iff _ _).mpr hHF
  refine ⟨Gg,Hg,hGg,?_,hone',?_⟩
  · intro j
    rw [hzero']
    exact hF j
  · rw [hHpoint,hFpoint]

omit [ProperSpace E] in
/-- The empty-boundary (zero-simplex) geometry is also genuine: every point
family extends over the whole disk, with its original point germ unchanged. -/
theorem exists_disk_extension {P : Type*} [TopologicalSpace P]
    (g : Germ P E Q ({0} : Set E)) :
    ∃ G : Germ P E Q (closedBall 0 1), restrict origin_subset_disk G = g := by
  obtain ⟨R,rfl⟩ := exists_representative g
  obtain ⟨N,hDN,e,heN,G,_hG,hagree⟩ :=
    LashofDiskPointCompression.exists_point_germ_disk_extension
      R.domain (R.contains (mem_singleton 0)) R.family
  exact ⟨germ (ofFamily N hDN G),(germ_eq_iff _ _).mpr hagree⟩

end LashofRegularDiskBoundary

#print axioms LashofRegularDiskBoundary.exists_boundary_homotopy_filler
#print axioms LashofRegularDiskBoundary.exists_disk_extension
