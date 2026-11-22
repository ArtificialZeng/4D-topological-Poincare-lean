import R10FDesignFibersR43
import RGCNonVacuity

noncomputable section
set_option autoImplicit false
open Set Topology
open scoped Manifold

namespace Poincare4D.R10F.R43

open FiniteBranchingPlumbingTower (LevelTree)
open PlacementContractR3 JointAssociation JointAssociationR4 ActualBetaDesignR4
open R42

variable {T : LevelTree} {D : SBDefiningData T} (B : BetaPresentationR4 D)

/-- Closing the complementary component adds points only on the design side. -/
theorem bareGap_inter_unexplored (j : B.Unexplored) :
    B.bareGap j ∩ B.openDesignᶜ = connectedComponentIn B.openDesignᶜ j.val := by
  let i : B.Unexplored → D.Retained := Subtype.val
  have hi : IsEmbedding i := IsEmbedding.subtypeVal
  have hC : connectedComponentIn B.openDesignᶜ j.val = i '' connectedComponent j :=
    connectedComponentIn_eq_image j.property
  ext x
  constructor
  · rintro ⟨hx,hu⟩
    let z : B.Unexplored := ⟨x,hu⟩
    have h : z ∈ i ⁻¹' closure (i '' connectedComponent j) := by
      change x ∈ closure (i '' connectedComponent j)
      rwa [BetaPresentationR4.bareGap, hC] at hx
    rw [← hi.closure_eq_preimage_closure_image, isClosed_connectedComponent.closure_eq] at h
    rw [hC]
    exact ⟨z,h,rfl⟩
  · intro hx
    exact ⟨subset_closure hx, connectedComponentIn_subset _ _ hx⟩

theorem bareGap_off_design_eq {u v : B.Unexplored} {x : D.Retained}
    (hx : x ∉ B.openDesign) (hu : x ∈ B.bareGap u) (hv : x ∈ B.bareGap v) :
    B.bareGap u = B.bareGap v := by
  have hu' : x ∈ connectedComponentIn B.openDesignᶜ u.val :=
    bareGap_inter_unexplored B u ▸ ⟨hu,hx⟩
  have hv' : x ∈ connectedComponentIn B.openDesignᶜ v.val :=
    bareGap_inter_unexplored B v ▸ ⟨hv,hx⟩
  have he (w : B.Unexplored) (hw : x ∈ connectedComponentIn B.openDesignᶜ w.val) :
      (⟨x,hx⟩ : B.Unexplored) ∈ connectedComponent w := by
    rw [connectedComponentIn_eq_image w.property] at hw
    obtain ⟨z,hz,hzx⟩ := hw
    exact (Subtype.ext hzx : z = (⟨x,hx⟩ : B.Unexplored)) ▸ hz
  have eq : connectedComponent u = connectedComponent v :=
    (connectedComponent_eq (he u hu')).trans (connectedComponent_eq (he v hv')).symm
  rw [BetaPresentationR4.bareGap, BetaPresentationR4.bareGap,
    connectedComponentIn_eq_image u.property, connectedComponentIn_eq_image v.property, eq]

theorem bareGap_has_anchor {O : OrderedAssociation T} {Y : Type} [MetricSpace Y]
    (M : MeetingR4 O D Y) [LocallyConnectedSpace D.Retained] (j : M.B.Unexplored) :
    (M.B.bareGap j ∩ M.B.openDesign).Nonempty := by
  by_contra h
  have hs : M.B.bareGap j ⊆ M.B.openDesignᶜ := fun z hz hd => h ⟨z,hz,hd⟩
  have he : M.B.bareGap j = connectedComponentIn M.B.openDesignᶜ j.val := by
    rw [← bareGap_inter_unexplored]
    exact (inter_eq_left.mpr hs).symm
  have hoU : IsOpen M.B.openDesignᶜ :=
    (M.B.design_closed.preimage continuous_subtype_val).isOpen_compl
  have ho : IsOpen (M.B.bareGap j) := he ▸ hoU.connectedComponentIn
  have hc : IsClosed (M.B.bareGap j) := isClosed_closure
  let F := M.B.q ⁻¹' {M.B.q j.val}
  have hj : j.val ∈ M.B.bareGap j := subset_closure (mem_connectedComponentIn j.2)
  have hpre : IsPreconnected F := by
    change IsPreconnected (M.B.q ⁻¹' {M.B.q j.val})
    rw [beta_gapPlus_fiber M.B ⟨j.val,bareGap_subset_support M.B j hj⟩]
    exact isPreconnected_connectedComponentIn
  have hsub : F ⊆ M.B.bareGap j ∪ (M.B.bareGap j)ᶜ := by simp
  have hd : F ∩ (M.B.bareGap j ∩ (M.B.bareGap j)ᶜ) = ∅ := by simp
  rcases isPreconnected_iff_subset_of_disjoint.mp hpre
      (M.B.bareGap j) (M.B.bareGap j)ᶜ ho hc.isOpen_compl hsub hd with hF | hF
  · obtain ⟨x,hD,hq⟩ := designFiber_nonempty M (M.B.q j.val)
    exact hs (hF hq) hD
  · exact hF (by rfl : j.val ∈ F) hj

theorem actual_retained_locallyConnected {T : LevelTree} {D : SBDefiningData T}
    (hD : R10F.DefinesActual D) : LocallyConnectedSpace D.Retained := by
  change D = ActualStableStage.definingData T D.infinite at hD
  rw [hD]
  let G := (PlacementContractR4.retainedGeometryR4_explicit D.infinite).some
  letI := G.charts
  letI := ChartedSpace.locallyPathConnectedSpace (EuclideanHalfSpace 4)
    (ActualStableStage.definingData T D.infinite).Retained
  infer_instance

end Poincare4D.R10F.R43
