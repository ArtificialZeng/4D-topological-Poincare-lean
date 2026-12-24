import Submission.P4D.Port436
import Submission.P4D.CenteredConvexCompression
import Submission.P4D.RegularDiskBoundaryCompression

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


noncomputable section
open Set Metric Topology
open scoped ContinuousMap
open LashofHandleContract (RegularFamily AgreeNear)
open LashofRegularGerms LashofSimplexHornPair LashofHornFaceCoordinates
open LashofHornGermRepresentatives LashofLocalGermRestriction
open LashofRegularBoundaryPasting LashofRegularDiskBoundary

namespace LashofCompactConvexBoundary
variable {E Q : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace Q] {K : Set E} {p : E}

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem point_subset (hpK : p ∈ K) : ({p}:Set E) ⊆ K := by
  intro x hx
  rwa [mem_singleton_iff.mp hx]

/-- The original full-boundary data on an arbitrary compact convex carrier
admit an actual extension up to the prescribed-boundary homotopy, stationary
as the same original center germ. Exact RLP remains a separate consumer. -/
theorem exists_boundary_homotopy_filler
    (hK : IsCompact K) (hconv : Convex ℝ K) (hpK : p ∈ K) (m : ℕ)
    (f : Fin (m+2) → Germ (Face m) E Q K)
    (hcompat : ∀ (a : Fin (m+2)) (b : Fin (m+1)),
      reparam (f a) (cofaceMap b) =
        reparam (f (a.succAbove b)) (cofaceMap (b.predAbove a)))
    (g : Germ (Simplex m) E Q ({p}:Set E))
    (hbase : ∀ j : Fin (m+2),
      restrict (point_subset hpK) (f j) = reparam g (cofaceMap j)) :
    ∃ (G : Germ (Simplex m) E Q K)
      (H : Germ (Boundary m × unitInterval) E Q K),
      restrict (point_subset hpK) G = g ∧
      (∀ j, reparam (reparam H (atTime 0)) (faceInBoundary j) = f j) ∧
      reparam H (atTime 1) = reparam G (boundaryInclusion m) ∧
      restrict (point_subset hpK) H =
        reparam (reparam g (boundaryInclusion m))
          (ContinuousMap.fst : C(Boundary m × unitInterval,Boundary m)) := by
  obtain ⟨V,hKV,F,U,hpU,B,hF,hB,hagree⟩ :=
    exists_boundary_comparison_representatives m (point_subset hpK) f hcompat g hbase
  obtain ⟨N,hKN,hNV,e,heN,G,H,hG,hzero,hone,hHF,hGB⟩ :=
    LashofCompactConvexCompression.exists_compact_convex_comparison_at
      K hK hconv p hpK V U hKV F B (boundaryInclusion m) hagree
  let Gg := germ (ofFamily N hKN G)
  let Hg := germ (ofFamily N hKN H)
  have hGg : restrict (point_subset hpK) Gg = g := by
    have h : restrict (point_subset hpK) Gg = germ (ofFamily U hpU B) :=
      (germ_eq_iff _ _).mpr hGB
    exact h.trans hB
  have hzero' : reparam Hg (atTime 0) = germ (ofFamily V hKV F) :=
    (germ_eq_iff _ _).mpr ⟨N,hKN,le_rfl,hNV,hzero⟩
  have hone' : reparam Hg (atTime 1) = reparam Gg (boundaryInclusion m) :=
    (germ_eq_iff _ _).mpr ⟨N,hKN,le_rfl,le_rfl,hone⟩
  have hFpoint : restrict (point_subset hpK) (germ (ofFamily V hKV F)) =
      reparam g (boundaryInclusion m) := by
    rw [← hB]
    exact (germ_eq_iff _ _).mpr hagree
  have hHpoint : restrict (point_subset hpK) Hg =
      reparam (restrict (point_subset hpK) (germ (ofFamily V hKV F)))
        (ContinuousMap.fst : C(Boundary m × unitInterval,Boundary m)) :=
    (germ_eq_iff _ _).mpr hHF
  refine ⟨Gg,Hg,hGg,?_,hone',?_⟩
  · intro j
    rw [hzero']
    exact hF j
  · rw [hHpoint,hFpoint]

/-- Empty-parameter boundary data are constructed, not assumed, so an arbitrary
original point family extends even when no carrier family was supplied. -/
theorem exists_point_family_extension
    (hK : IsCompact K) (hconv : Convex ℝ K) (hpK : p ∈ K)
    {B : Type*} [TopologicalSpace B] (U : TopologicalSpace.Opens E) (hpU : p ∈ U)
    (H : RegularFamily B U Q) :
    ∃ (N : TopologicalSpace.Opens E) (_hKN : K ⊆ N)
      (e : E ≃ₜ E) (heN : MapsTo e N U) (G : RegularFamily B N Q),
      (∀ b (x:N), G.eval (b,x) = H.eval (b,⟨e x.val,heN x.property⟩)) ∧
      AgreeNear ({p}:Set E) G.eval H.eval := by
  let F : RegularFamily Empty (⊤ : TopologicalSpace.Opens E) Q := {
    eval := ⟨fun z => isEmptyElim z.1,
      continuous_iff_continuousAt.mpr (fun z => isEmptyElim z.1)⟩
    regular := by intro z; exact isEmptyElim z.1 }
  let r : C(Empty,B) := ⟨isEmptyElim,
    continuous_iff_continuousAt.mpr (fun z => isEmptyElim z)⟩
  have hagree : AgreeNear ({p}:Set E) F.eval (H.along r) := by
    refine ⟨U,?_,le_top,le_rfl,?_⟩
    · intro x hx
      rwa [mem_singleton_iff.mp hx]
    · intro a _
      exact isEmptyElim a
  obtain ⟨N,hKN,_hNV,e,heN,G,_J,hG,_h0,_h1,_hJF,hGH⟩ :=
    LashofCompactConvexCompression.exists_compact_convex_comparison_at
      K hK hconv p hpK ⊤ U (fun _ _ => trivial) F H r hagree
  exact ⟨N,hKN,e,heN,G,hG,hGH⟩

/-- The zero-simplex point germ extends over the original compact convex K. -/
theorem exists_germ_extension
    (hK : IsCompact K) (hconv : Convex ℝ K) (hpK : p ∈ K)
    {P : Type*} [TopologicalSpace P] (g : Germ P E Q ({p}:Set E)) :
    ∃ G : Germ P E Q K, restrict (point_subset hpK) G = g := by
  obtain ⟨R,rfl⟩ := exists_representative g
  obtain ⟨N,hKN,e,heN,G,_hG,hagree⟩ :=
    exists_point_family_extension hK hconv hpK R.domain
      (R.contains (mem_singleton _)) R.family
  exact ⟨germ (ofFamily N hKN G),(germ_eq_iff _ _).mpr hagree⟩

end LashofCompactConvexBoundary
#print axioms LashofCompactConvexBoundary.point_subset
#print axioms LashofCompactConvexBoundary.exists_boundary_homotopy_filler
#print axioms LashofCompactConvexBoundary.exists_point_family_extension
#print axioms LashofCompactConvexBoundary.exists_germ_extension
