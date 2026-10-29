import MarkedBoundaryAvoidanceRoomCore

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualMarkedBoundaryRefinement
open Set Function Metric Topology
open scoped Manifold ContDiff
open ManifoldRelativeImmersion ActualOriginalSameCapBoundaryFrame
open ActualOriginalBoundarySelfCleaning ActualMarkedComparisonPhysicalRoom
open ActualOriginalMarkedBoundaryIsolation

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X]

/-- All closed circle/disk parameters lie in the corresponding literal open room. -/
theorem closed_parameters_mem_room {δ r : ℝ} (hδ : 0<δ) (hr : 0<r)
    (p : Circle × closedBall (0:ℂ) (r/2)) :
    ((p.1:ℂ),(p.2:ℂ))∈markedBoundaryAnnulus δ ×ˢ ball (0:ℂ) r := by
  refine ⟨self_subset_thickening hδ _ p.1.property,?_⟩
  exact mem_ball_zero_iff.mpr
    ((mem_closedBall_zero_iff.mp p.2.property).trans_lt (half_lt_self hr))

/-- Restrict the SAME stored chart marking to any smaller entire open parameter room. -/
def restrictMarkedBoundarySolidTorus (cap : ℂ → X)
    (c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞) (β : ℂ) (a : ℝ)
    (S : MarkedBoundarySolidTorus cap c β a)
    (δ r : ℝ) (hδ : 0<δ) (hδa : δ<a) (hr : 0<r)
    (hSub : markedBoundaryAnnulus δ ×ˢ ball (0:ℂ) r ⊆
      markedBoundaryAnnulus S.delta ×ˢ ball (0:ℂ) S.radius) :
    MarkedBoundarySolidTorus cap c β a := by
  let V := markedBoundaryAnnulus δ ×ˢ ball (0:ℂ) r
  let V0 := markedBoundaryAnnulus S.delta ×ˢ ball (0:ℂ) S.radius
  have hVo : IsOpen V := isOpen_thickening.prod isOpen_ball
  have hV0o : IsOpen V0 := isOpen_thickening.prod isOpen_ball
  let inc : V → V0 := fun p => ⟨p.val,hSub p.property⟩
  have hInc : IsOpenEmbedding inc :=
    IsOpenEmbedding.of_comp inc hV0o.isOpenEmbedding_subtypeVal hVo.isOpenEmbedding_subtypeVal
  have hOpen : IsOpenEmbedding (fun p : V => markedBoundaryPhysical c β p.val) :=
    S.open_embedding.comp hInc
  let closedInc : (Circle × closedBall (0:ℂ) (r/2)) → V :=
    fun p => ⟨((p.1:ℂ),(p.2:ℂ)),closed_parameters_mem_room hδ hr p⟩
  have hClosedInc : Continuous closedInc :=
    (show Continuous (fun p : Circle × closedBall (0:ℂ) (r/2) => ((p.1:ℂ),(p.2:ℂ)))
      by fun_prop).subtype_mk (closed_parameters_mem_room hδ hr)
  have hClosedIncInj : Injective closedInc := by
    intro p q h
    have hv : ((p.1:ℂ),(p.2:ℂ))=((q.1:ℂ),(q.2:ℂ)) := congrArg Subtype.val h
    exact Prod.ext (Circle.ext (congrArg Prod.fst hv)) (Subtype.ext (congrArg Prod.snd hv))
  have hClosedCont : Continuous (markedBoundaryClosedMap c β r) := by
    change Continuous ((fun p : V => markedBoundaryPhysical c β p.val) ∘ closedInc)
    exact hOpen.continuous.comp hClosedInc
  have hClosedInj : Injective (markedBoundaryClosedMap c β r) := by
    change Injective ((fun p : V => markedBoundaryPhysical c β p.val) ∘ closedInc)
    exact hOpen.injective.comp hClosedIncInj
  exact {
    delta := δ
    delta_pos := hδ
    delta_lt := hδa
    radius := r
    radius_pos := hr
    source_valid := by
      intro p hp
      exact S.source_valid (hSub hp)
    smooth := S.smooth.mono hSub
    local_diffeomorphism := fun p hp => S.local_diffeomorphism p (hSub hp)
    open_embedding := hOpen
    zero := by
      intro z hz
      have hpoint : (z,(0:ℂ))∈markedBoundaryAnnulus δ ×ˢ ball (0:ℂ) r :=
        ⟨hz,mem_ball_self hr⟩
      exact S.zero z (@hSub (z,0) hpoint).1
    closed_source_valid := fun p => S.source_valid (hSub (closed_parameters_mem_room hδ hr p))
    closed_embedding := hClosedCont.isClosedEmbedding hClosedInj
    compact_range := isCompact_range hClosedCont
  }


omit [T2Space X] in
/-- Equality with ANY point of the whole cap forces the true zero source axis.
Distant cap parameters belong to the whole obstacle; the remaining ones use
both actual chart-source memberships and the original partial-map injectivity. -/
theorem cap_eq_forces_zero_of_avoids (cap g : ℂ → X) (C : Set ℂ)
    (c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞) (β : ℂ) (a : ℝ)
    (S : MarkedBoundarySolidTorus cap c β a) (p : ℂ × ℂ)
    (hp : p∈markedBoundaryAnnulus S.delta ×ˢ ball (0:ℂ) S.radius)
    (hclear : markedBoundaryPhysical c β p∉actualBoundaryObstacle cap g C S.delta)
    (x : ℂ) (hx : x∈disk) (heq : markedBoundaryPhysical c β p=cap x) :
    p.2=0 ∧ p.1=x := by
  have hxHalf : x∈markedBoundaryAnnulus (S.delta/2) := by
    by_contra hNot
    apply hclear
    rw [heq]
    exact Or.inl ⟨x,⟨hx,hNot⟩,rfl⟩
  have hxOld : x∈markedBoundaryAnnulus S.delta :=
    thickening_mono (half_lt_self S.delta_pos).le (sphere (0:ℂ) 1) hxHalf
  have hpSource : markedBoundaryTranslation β p∈c.source := S.source_valid hp
  have hxSource : markedBoundaryTranslation β (x,0)∈c.source :=
    S.source_valid ⟨hxOld,mem_ball_self S.radius_pos⟩
  have hCoords : (p.1,β+p.2)=(x,β+0) :=
    c.toPartialEquiv.injOn hpSource hxSource (heq.trans (S.zero x hxOld).symm)
  exact ⟨add_left_cancel (congrArg Prod.snd hCoords),congrArg Prod.fst hCoords⟩

end Poincare4D.ActualMarkedBoundaryRefinement
#print axioms Poincare4D.ActualMarkedBoundaryRefinement.restrictMarkedBoundarySolidTorus
