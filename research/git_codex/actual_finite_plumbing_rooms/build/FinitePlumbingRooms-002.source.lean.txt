import SameChartPlumbing
import FiniteRoomRadius

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Metric Topology
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualFinitePlumbingRooms
open CoreReembedding.WhitneyGeneralPosition ManifoldRelativeImmersion
open ActualDoublePointNormalForm ActualImmersionNormalFrame ActualImmersionSelfPairs
open ActualDoublePointPlumbing OriginalRawGenericWhitneyFilling

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
  {d : ℂ → X} {S : Set ℂ}

/-- Exact whole-source equality: forward uses the actual packet's no-hidden-sheet
law and actual chart axes; reverse uses the literal original branch inverses. -/
theorem whole_source_preimage (P : IsolatedDoublePointPacket d S) (i : P.representatives)
    {r : ℝ} (hr : 0 < r) (hrc : r < (P.normal_form i).radius)
    (hchart : closedPolydisk r ⊆ (P.normal_form i).chart.target)
    (hroom : closedRoom P i r ⊆ P.target i) :
    S ∩ d ⁻¹' closedRoom P i r =
      S ∩ (sourceClosedBall i.val.val.1 r ∪ sourceClosedBall i.val.val.2 r) := by
  let C := P.normal_form i
  have hzero : (0 : ℂ) ∈ closedBall (0 : ℂ) r := by
    simpa only [Metric.mem_closedBall,dist_self] using le_of_lt hr
  have hball {u : ℂ} (hu : u ∈ closedBall (0 : ℂ) r) : u ∈ ball (0 : ℂ) C.radius :=
    lt_of_le_of_lt (Metric.mem_closedBall.mp hu) hrc
  ext z
  constructor
  · rintro ⟨hzS,hzroom⟩
    have hzT := hroom hzroom
    obtain ⟨p,hp,heq⟩ := hzroom
    have hcoord : p = C.chart (d z) :=
      (C.chart.toOpenPartialHomeomorph.right_inv (hchart hp)).symm.trans (congrArg C.chart heq)
    rcases (P.no_hidden_sheet i z hzS).mp hzT with hl | hr'
    · have hu : z-i.val.val.1 ∈ closedBall (0 : ℂ) r := by
        have he := congrArg Prod.fst (hcoord.trans (P.source_left_axis i z hl))
        simpa only [he] using hp.1
      exact ⟨hzS,Or.inl ⟨z-i.val.val.1,hu,by abel_nf⟩⟩
    · have hv : z-i.val.val.2 ∈ closedBall (0 : ℂ) r := by
        have he := congrArg Prod.snd (hcoord.trans (P.source_right_axis i z hr'))
        simpa only [he] using hp.2
      exact ⟨hzS,Or.inr ⟨z-i.val.val.2,hv,by abel_nf⟩⟩
  · rintro ⟨hzS,hl | hr'⟩
    · obtain ⟨u,hu,rfl⟩ := hl
      exact ⟨hzS,⟨(u,0),⟨hu,hzero⟩,C.left_inverse u (hball hu)⟩⟩
    · obtain ⟨v,hv,rfl⟩ := hr'
      exact ⟨hzS,⟨(0,v),⟨hzero,hv⟩,C.right_inverse v (hball hv)⟩⟩

/-- Genuine finite room construction, including the empty representative case.
Every chart and both original normal quotient bases are retained literally. -/
theorem finitePlumbingRooms_of_packet (hd : ContMDiff IPlane JFour ∞ d)
    (P : IsolatedDoublePointPacket d S) : Nonempty (FinitePlumbingRooms P) := by
  let : Fintype P.representatives := P.representatives_finite.fintype
  choose ε hε hgood using (fun i : P.representatives => point_room_radius P i)
  obtain ⟨r,hr,hrs⟩ := finite_common_positive_radius ε hε
  have hrc (i : P.representatives) : r < (P.normal_form i).radius := (hgood i r hr (hrs i)).1
  have hchart (i : P.representatives) : closedPolydisk r ⊆ (P.normal_form i).chart.target :=
    (hgood i r hr (hrs i)).2.1
  have hroom (i : P.representatives) : closedRoom P i r ⊆ P.target i :=
    (hgood i r hr (hrs i)).2.2.1
  have hl (i : P.representatives) : sourceClosedBall i.val.val.1 r ⊆ P.source_left i :=
    (hgood i r hr (hrs i)).2.2.2.1
  have hr' (i : P.representatives) : sourceClosedBall i.val.val.2 r ⊆ P.source_right i :=
    (hgood i r hr (hrs i)).2.2.2.2
  let L := fun i : P.representatives => sameChartPlumbing hd hd (P.normal_form i) r hr (hrc i) (hchart i)
  have hzero : (0 : ℂ) ∈ closedBall (0 : ℂ) r := by
    simpa only [Metric.mem_closedBall,dist_self] using le_of_lt hr
  refine ⟨{
    radius := r
    radius_pos := hr
    plumbing := L
    same_chart := fun _ => rfl
    same_radius := fun _ => rfl
    room_subset_target := hroom
    room_compact := fun i => (L i).closed_compact.image_of_continuousOn
      ((P.normal_form i).chart.symm.contMDiffOn.continuousOn.mono (hchart i))
    room_center := fun i => ⟨(0,0),⟨hzero,hzero⟩,(L i).left_center⟩
    room_pairwise := fun _ _ hne => (P.target_pairwise hne).mono (hroom _) (hroom _)
    room_chart_exact := ?_
    left_source := hl
    right_source := hr'
    source_disjoint := fun i => (P.source_disjoint i).mono (hl i) (hr' i)
    source_pairwise := ?_
    preimage_exact := fun i => whole_source_preimage P i hr (hrc i) (hchart i) (hroom i) }⟩
  · intro i
    ext z
    constructor
    · rintro ⟨w,⟨p,hp,rfl⟩,rfl⟩
      have he : (P.normal_form i).chart ((P.normal_form i).chart.symm p) = p :=
        (P.normal_form i).chart.toOpenPartialHomeomorph.right_inv (hchart i hp)
      change (P.normal_form i).chart ((P.normal_form i).chart.symm p) ∈ closedPolydisk r
      rw [he]
      exact hp
    · intro hz
      exact ⟨(P.normal_form i).chart.symm z,⟨z,hz,rfl⟩,
        (P.normal_form i).chart.toOpenPartialHomeomorph.right_inv (hchart i hz)⟩
  · intro i j hne
    apply Set.disjoint_left.mpr
    intro z hzi hzj
    have hi : d z ∈ P.target i := hzi.elim
      (fun h => P.source_left_target i (hl i h))
      (fun h => P.source_right_target i (hr' i h))
    have hj : d z ∈ P.target j := hzj.elim
      (fun h => P.source_left_target j (hl j h))
      (fun h => P.source_right_target j (hr' j h))
    exact Set.disjoint_left.mp (P.target_pairwise hne) hi hj

/-- The exact frozen raw packet target, with no room, radius or chart-success premise. -/
theorem finitePlumbingRoomsTarget_holds : finitePlumbingRoomsTarget := by
  intro X _ _ _ _ d hd S _hS P
  exact finitePlumbingRooms_of_packet hd P

end Poincare4D.ActualFinitePlumbingRooms
