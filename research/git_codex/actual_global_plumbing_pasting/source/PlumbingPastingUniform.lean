import PlumbingPastingAssembly
import GlobalPlumbingConsumers

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Metric Topology Bundle
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualGlobalPlumbingPasting
open CoreReembedding.WhitneyGeneralPosition ManifoldRelativeImmersion
open ActualDoublePointNormalForm ActualImmersionNormalFrame ActualImmersionSelfPairs
open ActualImmersedNormalThickening ActualDoublePointPlumbing
open ActualFinitePlumbingRooms OriginalRawGenericWhitneyFilling

open ActualGlobalPlumbingCompatibility
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]

variable {d : ℂ → X} {S : Set ℂ} {P : IsolatedDoublePointPacket d S}

/-- Positive finite minimum, including an empty family. -/
theorem finite_positive_lower {ι : Type} [Fintype ι] (a : ι → ℝ) (ha : ∀ i,0<a i) :
    ∃ r : ℝ, 0<r ∧ ∀ i,r≤a i := by
  have hh : ∀ t : Finset ι, ∃ r : ℝ,0<r ∧ ∀ i∈t,r≤a i := by
    intro t
    induction t using Finset.induction_on with
    | empty => exact ⟨1,by norm_num,by simp⟩
    | @insert i t hi ih =>
      obtain ⟨r,hr,hh⟩ := ih
      refine ⟨min (a i) r,lt_min (ha i) hr,?_⟩
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact min_le_left _ _
      · exact (min_le_right _ _).trans (hh j hj)
  obtain ⟨r,hr,hh⟩ := hh Finset.univ
  exact ⟨r,hr,fun i=>hh i (Finset.mem_univ i)⟩

theorem interior_source_room (x : ℂ) (hx : x∈interior S) :
    ∃ r : ℝ,0<r ∧ sourceClosedBall x r⊆interior S := by
  obtain ⟨ε,hε,hh⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
  refine ⟨ε/2,half_pos hε,?_⟩
  rintro z ⟨u,hu,rfl⟩
  apply hh
  have he : dist (x+u) x=dist u 0 := by simp [dist_eq_norm]
  rw [mem_ball,he]
  exact lt_of_le_of_lt hu (half_lt_self hε)

/-- Finite actual assembly and uniform SAME-map native rank produce exactly
all fields of the old compatibility record. -/
theorem complete_actual_assembly (A : AssembledFamily d S P) (hS : IsCompact S)
    (hcenters : ∀ i : P.representatives, i.val.val.1∈interior S ∧ i.val.val.2∈interior S) :
    Nonempty (CompatiblePlumbingData d S P) := by
  let W := A.W
  letI := P.representatives_finite.fintype
  have hc : ∀ k : BranchLabel P,branchCenter k∈interior S := by
    rintro ⟨i,b⟩
    cases b
    · exact (hcenters i).1
    · exact (hcenters i).2
  choose a ha hroom using fun k=>interior_source_room (branchCenter k) (hc k)
  obtain ⟨ε,hε,hεa⟩ := finite_positive_lower a ha
  obtain ⟨b,hb,hbr⟩ := finite_positive_lower
    (fun k : BranchLabel P=>(originalBranch W k).radius/4)
    (fun k=>div_pos (originalBranch W k).positive (by norm_num))
  obtain ⟨O,hO,hSO,r,hr,hprod,hrank⟩ := uniform_native_full_rank_room
    (assembledH W) S W.J.free.Omega hS W.J.free.open_Omega W.J.free.source_sub
    W.J.free.rho W.J.free.rho_pos A.smooth (fun z hz=>A.rank z (W.J.free.source_sub hz))
  let δ := min W.J.rooms.radius (min ε b)
  let ρ := min r b
  have hδ : 0<δ := lt_min W.J.rooms.radius_pos (lt_min hε hb)
  have hρ : 0<ρ := lt_min hr hb
  have hδb : δ≤b := (min_le_right _ _).trans (min_le_right _ _)
  have hδa : ∀ k : BranchLabel P,δ≤a k := fun k=>
    ((min_le_right _ _).trans (min_le_left _ _)).trans (hεa k)
  have hsource : ∀ k : BranchLabel P,sourceClosedBall (branchCenter k) δ⊆interior S := by
    intro k
    exact (image_mono (closedBall_subset_closedBall (hδa k))).trans (hroom k)
  have hsmall : O ×ˢ ball (0:ℂ) ρ⊆O ×ˢ ball (0:ℂ) r :=
    Set.prod_mono Subset.rfl (ball_subset_ball (min_le_left _ _))
  have hsourceO : ∀ k : BranchLabel P,(fun u : ℂ=>branchCenter k+u) '' ball 0 δ⊆O := by
    intro k z hz
    apply hSO
    apply interior_subset
    apply hsource k
    exact image_mono ball_subset_closedBall hz
  have hmatch : ∀ k : BranchLabel P,∀ u∈ball (0:ℂ) δ,∀ w∈ball (0:ℂ) ρ,
      assembledH W (branchCenter k+u,w)=branchLocal W k (u,w) := by
    intro k u hu w hw
    exact A.plateau k u (ball_subset_ball (hδb.trans (hbr k)) hu) w
      (ball_subset_ball ((min_le_right _ _).trans (hbr k)) hw)
  refine ⟨{
    jets := W.J
    Omega := O
    open_Omega := hO
    source_sub := hSO
    rho := ρ
    rho_pos := hρ
    delta := δ
    delta_pos := hδ
    delta_room := min_le_left _ _
    source_interior := fun i=>⟨hsource (i,false),hsource (i,true)⟩
    H := assembledH W
    smooth := A.smooth.mono (hsmall.trans hprod)
    zero := ?_
    rank := fun p hp=>hrank p (hsmall hp)
    left_source_room := fun i=>hsourceO (i,false)
    right_source_room := fun i=>hsourceO (i,true)
    left_matches := fun i u hu w hw=>hmatch (i,false) u hu w hw
    right_matches := fun i u hu w hw=>hmatch (i,true) u hu w hw
    actual_transition := actual_local_transition W.J
  }⟩
  intro z hz
  have hm := hprod (show (z,(0:ℂ))∈O ×ˢ ball (0:ℂ) r from ⟨hz,mem_ball_self hr⟩)
  exact A.zero z hm.1

theorem actualAssembledPlumbingTarget_holds : actualAssembledPlumbingTarget := by
  intro X _ _ _ _ d hd S hS _ hr hi P hcenters
  obtain ⟨W⟩ := actual_supported_family d hd S hS hr hi P hcenters
  exact complete_actual_assembly (assemble_actual_family W) hS hcenters

theorem exact_old_full_raw_target_holds :
    ActualGlobalPlumbingCompatibility.actualGlobalPlumbingCompatibilityTarget :=
  actualAssembledPlumbingTarget_holds

end Poincare4D.ActualGlobalPlumbingPasting
