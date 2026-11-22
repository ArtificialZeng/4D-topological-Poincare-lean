import H2KMarkTouchingFootprints
import Mathlib.Analysis.Normed.Module.Connected

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.H2K.CoordinateFootprint
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open H2F H2L H2J A2X NativeComparisonTransport

variable {D : Type} [TopologicalSpace D] [T2Space D] [ChartedSpace Euclidean4 D]

theorem mark_footprint_frontier (B : H2L.CoordinateFootprint D) :
    frontier B.carrier = (chartAt Euclidean4 B.centre).symm ''
      Metric.sphere (chartAt Euclidean4 B.centre B.centre) B.radius := by
  let e := chartAt Euclidean4 B.centre
  let c := e B.centre
  have hI : e.symm '' Metric.ball c B.radius ⊆ interior B.carrier :=
    interior_maximal (image_mono Metric.ball_subset_closedBall)
      (e.isOpen_image_symm_of_subset_target Metric.isOpen_ball
        (Metric.ball_subset_closedBall.trans B.target))
  rw [frontier,B.compact.isClosed.closure_eq]
  ext y
  constructor
  · rintro ⟨hy,hn⟩
    obtain ⟨z,hz,rfl⟩ := hy
    have hle := Metric.mem_closedBall.1 hz
    have hge : B.radius ≤ dist z c := le_of_not_gt fun h =>
      hn (hI (mem_image_of_mem _ h))
    exact ⟨z,Metric.mem_sphere.2 (hle.antisymm hge),rfl⟩
  · rintro ⟨z,hz,rfl⟩
    have h := Metric.mem_sphere.1 hz
    have hclosed : z ∈ Metric.closedBall c B.radius := Metric.mem_closedBall.2 h.le
    refine ⟨mem_image_of_mem _ hclosed,?_⟩
    intro hi
    have hp := mark_footprint_interior_image B (mem_image_of_mem _ hi)
    change dist (e (e.symm z)) c < B.radius at hp
    rw [e.right_inv (B.target hclosed),h] at hp
    exact (lt_irrefl _) hp

theorem mark_footprint_frontier_connected (B : H2L.CoordinateFootprint D) :
    IsConnected (frontier B.carrier) := by
  rw [mark_footprint_frontier]
  have hdim : 1 < Module.rank ℝ Euclidean4 :=
    Module.one_lt_rank_of_one_lt_finrank (by simp [Euclidean4])
  apply (isConnected_sphere hdim _ B.positive.le).image
  exact (chartAt Euclidean4 B.centre).symm.continuousOn.mono
    (fun _ h => B.target (Metric.mem_closedBall.2 (Metric.mem_sphere.1 h).le))

/-- An actual touching contact can be chosen on the exterior frontier
of the union, even if some other contacts fill a neighborhood. -/
theorem mark_exposed_contact (A B : H2L.CoordinateFootprint D)
    (ht : (A.carrier ∩ B.carrier).Nonempty)
    (hd : Disjoint A.carrier (interior B.carrier))
    (hs : (frontier B.carrier \ A.carrier).Nonempty) :
    ∃ p, p ∈ frontier A.carrier ∧ p ∈ frontier B.carrier ∧
      p ∈ frontier (A.carrier ∪ B.carrier) := by
  have hfront : ∀ p ∈ frontier B.carrier, p ∈ interior (A.carrier ∪ B.carrier) → p ∈ A.carrier := by
    intro p hp hi
    by_contra hA
    apply hp.2
    apply mem_interior_iff_mem_nhds.2
    filter_upwards [A.compact.isClosed.isOpen_compl.mem_nhds hA,
      isOpen_interior.mem_nhds hi] with y hy hI
    have hU : y ∈ A.carrier ∪ B.carrier := interior_subset hI
    exact hU.resolve_left hy
  obtain ⟨a,ha,hb⟩ := ht
  have haf : a ∈ frontier B.carrier :=
    ⟨subset_closure hb,fun h => disjoint_left.1 hd ha h⟩
  have hx : ∃ p ∈ frontier B.carrier, p ∈ A.carrier ∧ p ∉ interior (A.carrier ∪ B.carrier) := by
    by_contra! hnone
    have hEq : (fun p : frontier B.carrier => p.val) ⁻¹' A.carrier =
        Subtype.val ⁻¹' interior (A.carrier ∪ B.carrier) := by
      ext p
      exact ⟨hnone p.val p.property, hfront p.val p.property⟩
    have : ConnectedSpace (frontier B.carrier) :=
      isConnected_iff_connectedSpace.1 (mark_footprint_frontier_connected B)
    have hc : IsClopen (Subtype.val ⁻¹' A.carrier : Set (frontier B.carrier)) :=
      ⟨A.compact.isClosed.preimage continuous_subtype_val,
        hEq.symm ▸ isOpen_interior.preimage continuous_subtype_val⟩
    rcases isClopen_iff.1 hc with h | h
    · have ha' : (⟨a,haf⟩ : frontier B.carrier) ∈ Subtype.val ⁻¹' A.carrier := ha
      rw [h] at ha'
      exact ha'.elim
    · obtain ⟨b,hbs,hbn⟩ := hs
      have hb' : (⟨b,hbs⟩ : frontier B.carrier) ∈ Subtype.val ⁻¹' A.carrier := by rw [h]; trivial
      exact hbn hb'
  obtain ⟨p,hp,hA,hU⟩ := hx
  have hB := B.compact.isClosed.frontier_subset hp
  refine ⟨p,⟨subset_closure hA,?_⟩,hp,⟨subset_closure (Or.inl hA),hU⟩⟩
  intro hAi
  have hbc := coordinateFootprint_denseInterior B hB
  obtain ⟨y,hy,hyi⟩ := mem_closure_iff.1 hbc _ isOpen_interior hAi
  exact disjoint_left.1 hd (interior_subset hy) hyi

end Poincare4D.H2K.CoordinateFootprint
