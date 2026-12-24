import Submission.P4D.Port436
import Submission.P4D.PhysicalCoordinateSplit
import Submission.P4D.ProtectedFaceComparison

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


open Set Metric Classical Topology
open DifferentialGeometry.Topology
open DifferentialGeometry.Topology.PiecewiseLinear

namespace EdwardsKirbyExpandedDerivedChart
open EdwardsKirbyDerivedHandlePair EdwardsKirbyUniformHandle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces] {s : Finset E} (hs : s ∈ K.faces)

include hs

/-- Actual geometric inputs for the protected uniform handle consumer, with its
literal first-k coordinates and original radii 1/4/5. D0 is the original closed
set separated by E-K property(3); the other old faces use the no-coface geometry.
Every point of the same original derived cell lies at free size at most 1/2. -/
theorem exists_physical_protected_chart
    (k : Index) (hdim : Module.finrank ℝ E = 4)
    (hK : IsCombinatorialManifoldWithBoundary 4 K)
    (hsB : s ∉ (boundaryComplex 4 K).faces) (hcard : s.card = k.val + 1)
    (U : TopologicalSpace.Opens E) (V D0 : Set E) (hV : IsOpen V) (hD0 : IsClosed D0)
    (hAU : (derivedNeighborhoodCell K s).space ⊆ U)
    (hAD0 : Disjoint (derivedNeighborhoodCell K s).space D0)
    (hBV : lowerTrace K s ⊆ V)
    (F : Set (Finset E)) (hF : F ⊆ K.faces) (hno : ∀ t ∈ F, ¬s ⊆ t)
    (Dp : Set E) (hDp : Dp ⊆ D0 ∪ faceCarrier K F) :
    ∃ (c : OpenPartialHomeomorph E4 E)
      (_hc : closedBall (0 : E4) 5 ⊆ c.source)
      (_hcU : MapsTo c (closedBall (0 : E4) 5) U),
      c.source = univ ∧
      (∀ v : E4, c v ∈ U ∧ c v ∉ D0) ∧
      (∀ v : Target k, attaching k v.val → freeSize k v.val ≤ 5 → c v.val ∈ V) ∧
      (∀ v : E4, c v ∈ (derivedNeighborhoodCell K s).space ↔
        v ∈ targetSet k ∧ freeSize k v ≤ 1 / 2) ∧
      (∀ v : Target k, c v.val ∈ lowerTrace K s ↔
        attaching k v.val ∧ freeSize k v.val ≤ 1 / 2) ∧
      (∀ v : Target k, c v.val ∈ Dp → attaching k v.val ∧ freeSize k v.val ≤ 1 / 2) ∧
      (∀ v : Source k, c v.val ∈ Dp → v ∈ sourceBoundary k) ∧
      Disjoint Dp ((fun v : Source k => c v.val) '' {v | 1 ≤ freeSize k v.val}) ∧
      (∀ x ∈ (derivedNeighborhoodCell K s).space,
        ∃ v : Source k, c v.val = x ∧ freeSize k v.val ≤ 1 / 2) := by
  obtain ⟨c₀, hsrc, hstar, hwhole, hside, hcell, htrace, himg, hprev, _⟩ :=
    exists_protected_expanded_chart K hs hdim hK hsB hcard (by have := k.isLt; omega)
      U V D0 U.isOpen hV hD0 hAU hAD0 hBV
  let G : E4 → E := fun v => c₀ (splitCoordinates k v)
  have hG : IsOpenEmbedding G := (c₀.isOpenEmbedding hsrc).comp (splitCoordinates k).isOpenEmbedding
  let c : OpenPartialHomeomorph E4 E := hG.toOpenPartialHomeomorph G
  have hcsource : c.source = univ := rfl
  have hc (v : E4) : c v = c₀ (splitCoordinates k v) := rfl
  have hc5 : closedBall (0 : E4) 5 ⊆ c.source := by rw [hcsource]; exact subset_univ _
  have hcU : MapsTo c (closedBall (0 : E4) 5) U := fun v _ => (hwhole (splitCoordinates k v)).1
  have hcell' (v : E4) : c v ∈ (derivedNeighborhoodCell K s).space ↔
      v ∈ targetSet k ∧ freeSize k v ≤ 1 / 2 := by
    rw [hc, hcell, splitCoordinates_side_norm, splitCoordinates_free_norm,
      ← mem_targetSet_iff_sideSize]
  have htrace' (v : Target k) : c v.val ∈ lowerTrace K s ↔
      attaching k v.val ∧ freeSize k v.val ≤ 1 / 2 := by
    rw [hc, htrace, splitCoordinates_side_norm, splitCoordinates_free_norm,
      ← attaching_iff_sideSize k v.val v.property]
  have hprotect (v : Target k) (hv : c v.val ∈ Dp) :
      attaching k v.val ∧ freeSize k v.val ≤ 1 / 2 := by
    rcases hDp hv with hvD | hvF
    · exact ((hwhole (splitCoordinates k v.val)).2 hvD).elim
    · have hpre := openStar_fixed_faces_mem_preceding K hs F hF hno
        (hstar (splitCoordinates k v.val)) hvF
      have hsidele : ‖(splitCoordinates k v.val).1‖ ≤ 1 := by
        rw [splitCoordinates_side_norm]
        exact (mem_targetSet_iff_sideSize k v.val).mp v.property
      have htr := (hprev (splitCoordinates k v.val) hsidele).mp hpre
      exact (htrace' v).mp htr
  have target_of_source (v : Source k) : v.val ∈ targetSet k :=
    (mem_targetSet_iff_sideSize k v.val).mpr ((mem_sourceSet_iff_sizes k v.val).mp v.property).1
  refine ⟨c, hc5, hcU, hcsource, fun v => hwhole (splitCoordinates k v), ?_,
    hcell', htrace', hprotect, ?_, ?_, ?_⟩
  · intro v hv _
    apply hside (splitCoordinates k v.val)
    rw [splitCoordinates_side_norm]
    exact (attaching_iff_sideSize k v.val v.property).mp hv
  · intro v hv
    have hp := hprotect ⟨v.val, target_of_source v⟩ hv
    exact (sourceBoundary_iff_sizes k v).mpr
      (Or.inl ((attaching_iff_sideSize k v.val (target_of_source v)).mp hp.1))
  · apply Set.disjoint_left.mpr
    rintro x hx ⟨v, hv, hvx⟩
    change c v.val = x at hvx
    have hcv : c v.val ∈ Dp := by rw [hvx]; exact hx
    have hp := hprotect ⟨v.val, target_of_source v⟩ hcv
    have hp2 : freeSize k v.val ≤ 1 / 2 := hp.2
    change 1 ≤ freeSize k v.val at hv
    linarith
  · intro x hx
    obtain ⟨p, hp, hpx⟩ := himg.symm ▸ hx
    let v : E4 := (splitCoordinates k).symm p
    have hsp : splitCoordinates k v = p := (splitCoordinates k).apply_symm_apply p
    have hsidesize : sideSize k v ≤ 1 := by
      rw [← splitCoordinates_side_norm k v, hsp]
      exact hp.1
    have hfreesize : freeSize k v ≤ 1 / 2 := by
      rw [← splitCoordinates_free_norm k v, hsp]
      exact hp.2
    have hvsource : v ∈ sourceSet k := (mem_sourceSet_iff_sizes k v).mpr
      ⟨hsidesize, hfreesize.trans (by norm_num : (1 / 2 : ℝ) ≤ 4)⟩
    refine ⟨⟨v, hvsource⟩, ?_, hfreesize⟩
    rw [hc, hsp]
    exact hpx

end EdwardsKirbyExpandedDerivedChart
