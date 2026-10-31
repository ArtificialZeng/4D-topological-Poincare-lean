import SelfPushOffTarget

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualSelfPlumbingPushOff
open Set Function Filter Metric Topology
open scoped Manifold ContDiff
open ManifoldRelativeImmersion ActualImmersionSelfPairs ActualDoublePointPlumbing
open ActualOriginalIsolatedMixedPlumbing ActualOriginalClosedMixedPairs
open ActualOriginalInteriorSelfPlumbing ActualOriginalFiniteSelfPlumbing

variable {X : Type} [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace 4) X]
variable {f : ℂ → X} {S : Set ℂ} {x y : ℂ} {q : X}
  (P : IsolatedSelfPlumbing f S x y q) {delta : ℂ}

theorem push_left_in (hd : delta∈closedBall (0:ℂ) P.localData.plumbing.radius)
    (u : ℂ) (hu : u∈closedBall (0:ℂ) P.localData.plumbing.radius) :
    leftPush P delta u∈P.localData.neighborhood :=
  P.localData.left_closed_in ⟨hu,hd⟩

theorem push_right_in (hd : delta∈closedBall (0:ℂ) P.localData.plumbing.radius)
    (v : ℂ) (hv : v∈closedBall (0:ℂ) P.localData.plumbing.radius) :
    rightPush P delta v∈P.localData.neighborhood :=
  P.localData.right_closed_in ⟨hv,hd⟩

theorem push_left_chart (hd : delta∈closedBall (0:ℂ) P.localData.plumbing.radius)
    (u : ℂ) (hu : u∈closedBall (0:ℂ) P.localData.plumbing.radius) :
    P.localData.plumbing.normalForm.chart (leftPush P delta u)=(u,delta) :=
  P.localData.plumbing.normalForm.chart.toOpenPartialHomeomorph.right_inv
    (P.localData.plumbing.closed_target ⟨hu,hd⟩)

theorem push_right_chart (hd : delta∈closedBall (0:ℂ) P.localData.plumbing.radius)
    (v : ℂ) (hv : v∈closedBall (0:ℂ) P.localData.plumbing.radius) :
    P.localData.plumbing.normalForm.chart (rightPush P delta v)=(delta,v) :=
  P.localData.plumbing.normalForm.chart.toOpenPartialHomeomorph.right_inv
    (P.localData.plumbing.closed_target ⟨hd,hv⟩)

theorem push_left_actual (hd : delta∈closedBall (0:ℂ) P.localData.plumbing.radius) :
    leftPush P delta 0=f (y+delta) := P.localData.plumbing.right_eq delta hd

theorem push_right_actual (hd : delta∈closedBall (0:ℂ) P.localData.plumbing.radius) :
    rightPush P delta 0=f (x+delta) := P.localData.plumbing.left_eq delta hd

theorem push_left_source (hd : delta∈closedBall (0:ℂ) P.localData.plumbing.radius) :
    y+delta∈S := P.right_subset (P.localData.right_actual_source delta hd)

theorem push_right_source (hd : delta∈closedBall (0:ℂ) P.localData.plumbing.radius) :
    x+delta∈S := P.left_subset (P.localData.left_actual_source delta hd)

theorem push_left_collision (hd : delta∈closedBall (0:ℂ) P.localData.plumbing.radius)
    (hne : delta≠0) (u : ℂ) (hu : u∈closedBall (0:ℂ) P.localData.plumbing.radius)
    (z : ℂ) (hz : z∈S) : f z=leftPush P delta u ↔ u=0 ∧ z=y+delta := by
  constructor
  · intro h
    have hn : f z∈P.localData.neighborhood := by
      rw [h]
      exact push_left_in P hd u hu
    have hc : P.localData.plumbing.normalForm.chart (f z)=(u,delta) := by
      rw [h]
      exact push_left_chart P hd u hu
    rcases P.whole_source_decomposition z hz hn with hl|hr
    · rw [P.localData.left_entire_axis z hl hn] at hc
      exact False.elim (hne (congrArg Prod.snd hc).symm)
    · rw [P.localData.right_entire_axis z hr hn] at hc
      refine ⟨(congrArg Prod.fst hc).symm,?_⟩
      simpa only [add_comm] using (sub_eq_iff_eq_add.mp (congrArg Prod.snd hc))
  · rintro ⟨rfl,rfl⟩
    exact (push_left_actual P hd).symm

theorem push_right_collision (hd : delta∈closedBall (0:ℂ) P.localData.plumbing.radius)
    (hne : delta≠0) (v : ℂ) (hv : v∈closedBall (0:ℂ) P.localData.plumbing.radius)
    (z : ℂ) (hz : z∈S) : f z=rightPush P delta v ↔ v=0 ∧ z=x+delta := by
  constructor
  · intro h
    have hn : f z∈P.localData.neighborhood := by
      rw [h]
      exact push_right_in P hd v hv
    have hc : P.localData.plumbing.normalForm.chart (f z)=(delta,v) := by
      rw [h]
      exact push_right_chart P hd v hv
    rcases P.whole_source_decomposition z hz hn with hl|hr
    · rw [P.localData.left_entire_axis z hl hn] at hc
      refine ⟨(congrArg Prod.snd hc).symm,?_⟩
      simpa only [add_comm] using (sub_eq_iff_eq_add.mp (congrArg Prod.fst hc))
    · rw [P.localData.right_entire_axis z hr hn] at hc
      exact False.elim (hne (congrArg Prod.fst hc).symm)
  · rintro ⟨rfl,rfl⟩
    exact (push_right_actual P hd).symm

theorem push_physical_distinct (hd : delta∈closedBall (0:ℂ) P.localData.plumbing.radius)
    (hne : delta≠0) : leftPush P delta 0≠rightPush P delta 0 := by
  intro h
  have hz : (0:ℂ)∈closedBall (0:ℂ) P.localData.plumbing.radius :=
    mem_closedBall_self P.localData.plumbing.radius_pos.le
  have he := congrArg (fun z => P.localData.plumbing.normalForm.chart z) h
  rw [push_left_chart P hd 0 hz,push_right_chart P hd 0 hz] at he
  exact hne (congrArg Prod.fst he).symm

theorem push_left_hits (hd : delta∈closedBall (0:ℂ) P.localData.plumbing.radius)
    (hne : delta≠0) : leftHits P delta={(0,y+delta)} := by
  ext p
  change (p.1∈closedBall (0:ℂ) P.localData.plumbing.radius ∧ p.2∈S ∧
    f p.2=leftPush P delta p.1) ↔ p=(0,y+delta)
  constructor
  · rintro ⟨hu,hz,h⟩
    rcases (push_left_collision P hd hne p.1 hu p.2 hz).mp h with ⟨h0,hy⟩
    exact Prod.ext h0 hy
  · rintro rfl
    exact ⟨mem_closedBall_self P.localData.plumbing.radius_pos.le,
      push_left_source P hd,(push_left_actual P hd).symm⟩

theorem push_right_hits (hd : delta∈closedBall (0:ℂ) P.localData.plumbing.radius)
    (hne : delta≠0) : rightHits P delta={(0,x+delta)} := by
  ext p
  change (p.1∈closedBall (0:ℂ) P.localData.plumbing.radius ∧ p.2∈S ∧
    f p.2=rightPush P delta p.1) ↔ p=(0,x+delta)
  constructor
  · rintro ⟨hv,hz,h⟩
    rcases (push_right_collision P hd hne p.1 hv p.2 hz).mp h with ⟨h0,hx⟩
    exact Prod.ext h0 hx
  · rintro rfl
    exact ⟨mem_closedBall_self P.localData.plumbing.radius_pos.le,
      push_right_source P hd,(push_right_actual P hd).symm⟩

end Poincare4D.ActualSelfPlumbingPushOff
#print axioms Poincare4D.ActualSelfPlumbingPushOff.push_left_collision
#print axioms Poincare4D.ActualSelfPlumbingPushOff.push_right_hits
