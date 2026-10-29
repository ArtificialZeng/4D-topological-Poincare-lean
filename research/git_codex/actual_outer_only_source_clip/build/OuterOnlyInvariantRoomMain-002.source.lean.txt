import OuterOnlyRadialCore

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualOuterOnlySourceClip
open Set Function Filter Metric Topology

/-- Compact-time tube separation proves the ACTUAL forward caller open. -/
lemma forward_caller_open {r : ℝ} (hr : 0 < r) (O : Set ℂ) (hO : IsOpen O) :
    IsOpen (forwardCaller r O) := by
  apply isOpen_iff_mem_nhds.mpr
  intro z hz
  have hrect : Icc (0:ℝ) 1 ×ˢ ({z} : Set ℂ) ⊆ (outerOnlyHomotopy r) ⁻¹' O := by
    rintro ⟨t,y⟩ ⟨ht,hy⟩
    have hyz : y=z := mem_singleton_iff.mp hy
    subst y
    exact hz t ht
  obtain ⟨A,V,hA,hV,hIA,hzV,hAV⟩ := generalized_tube_lemma isCompact_Icc isCompact_singleton
    (hO.preimage (outer_homotopy_continuous hr)) hrect
  apply Filter.mem_of_superset (hV.mem_nhds (hzV (mem_singleton z)))
  intro y hy t ht
  exact hAV ⟨hIA ht,hy⟩

lemma forward_caller_subset (r : ℝ) (O : Set ℂ) : forwardCaller r O ⊆ O := by
  intro z hz
  have h := hz 0 ⟨le_rfl,zero_le_one⟩
  rw [outer_homotopy_start] at h
  exact h

/-- Every caller point in the WHOLE original disk belongs to the new room;
there is no need for it to be in the chosen residual R. -/
lemma disk_caller_in_forward {r : ℝ} (hr : 0 < r) (O : Set ℂ) :
    O ∩ closedBall (0:ℂ) r ⊆ forwardCaller r O := by
  intro z hz t _ht
  rw [outer_homotopy_fixed hr t hz.2]
  exact hz.1

lemma forward_caller_invariant {r : ℝ} (hr : 0 < r) (O : Set ℂ)
    (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
    MapsTo (fun z => outerOnlyHomotopy r (t,z)) (forwardCaller r O) (forwardCaller r O) := by
  intro z hz s hs
  rw [outer_homotopy_semigroup hr s ht z]
  exact hz (s+t-s*t) (composed_time_mem hs ht)

lemma forward_caller_endpoint {r : ℝ} (hr : 0 < r) (O : Set ℂ) :
    MapsTo (outerOnlyClip r) (forwardCaller r O)
      (forwardCaller r O ∩ closedBall (0:ℂ) r) := by
  intro z hz
  have hu := forward_caller_invariant hr O 1 ⟨zero_le_one,le_rfl⟩ hz
  change outerOnlyHomotopy r (1,z) ∈ forwardCaller r O at hu
  rw [outer_homotopy_finish] at hu
  exact ⟨hu,outer_clip_mem hr z⟩

theorem outerOnlyInvariantRoomTarget_holds : outerOnlyInvariantRoomTarget := by
  intro r R O hr _hRcompact hRdisk hO hRO
  obtain ⟨G⟩ := outerOnlyClipTarget_holds r hr
  exact ⟨{
    geometry := G
    U := forwardCaller r O
    U_formula := rfl
    U_open := forward_caller_open hr O hO
    residual_in := fun z hz => disk_caller_in_forward hr O ⟨hRO hz,hRdisk hz⟩
    caller_in := forward_caller_subset r O
    invariant := forward_caller_invariant hr O
    endpoint_in := forward_caller_endpoint hr O
  }⟩

end Poincare4D.ActualOuterOnlySourceClip
#print axioms Poincare4D.ActualOuterOnlySourceClip.outerOnlyInvariantRoomTarget_holds
