import H3XNativeSlideOrientation

/-! Two local tests for the geometric promises. Parallel translation of a
transverse coordinate plane has exactly one physical hit for every offset.
Bare connectedness alone does not give clearance past an arbitrary wall. -/
noncomputable section
set_option autoImplicit false
open Set Function Topology Matrix
namespace Poincare4D.H3X
namespace ParallelTrackReference

def belt (t : ℝ) : Set PairPoint :=
  range (fun z : ℝ × ℝ => (z.1,z.2,t,0))

def ascender : Set PairPoint :=
  range (fun z : ℝ × ℝ => (0,0,z.1,z.2))

theorem exact_hit (t : ℝ) : belt t ∩ ascender = {(0,0,t,0)} := by
  ext p
  constructor
  · rintro ⟨⟨u,rfl⟩,⟨v,h⟩⟩
    have h0 := congrArg (fun q : PairPoint => q.1) h
    have h1 := congrArg (fun q : PairPoint => q.2.1) h
    change 0 = u.1 at h0
    change 0 = u.2 at h1
    apply mem_singleton_iff.mpr
    change (u.1,u.2,t,(0 : ℝ)) = (0,0,t,0)
    rw [← h0, ← h1]
  · intro hp
    rw [mem_singleton_iff.mp hp]
    exact ⟨⟨(0,0),rfl⟩,⟨(t,0),rfl⟩⟩

def normals (c : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.diagonal ![c,1,1,1]

theorem normal_columns (c : ℝ) (v : Fin 4 → ℝ) :
    (normals c).mulVec v = ![c * v 0,v 1,v 2,v 3] := by
  ext j
  fin_cases j <;> simp [normals,Matrix.mulVec_diagonal]

theorem normal_det (c : ℝ) : (normals c).det = c := by
  simp [normals, Matrix.det_diagonal, Fin.prod_univ_succ]

theorem parallel_track_nonvacuous (c : ℝ) (hc : c = 1 ∨ c = -1) :
    (∀ t, belt t ∩ ascender = {(0,0,t,0)}) ∧
    Nonempty (NativeHitDetTrack (normals c).det (normals c).det) := by
  have hn : (normals c).det ≠ 0 := by
    rw [normal_det]
    rcases hc with rfl | rfl <;> norm_num
  exact ⟨exact_hit,⟨⟨fun _ => (normals c).det,continuousOn_const,fun _ _ => hn,rfl,rfl⟩⟩⟩

def wall : Set PairPoint := {x | x.1 = 0}

theorem connected_wall_countertest :
    PathConnectedSpace PairPoint ∧
    ¬ JoinedIn wallᶜ (-1,0,0,0) (1,0,0,0) := by
  refine ⟨inferInstance,?_⟩
  rintro ⟨γ,hγ⟩
  let f : ℝ → ℝ := fun r => (γ.extend r).1
  have hf : Continuous f := continuous_fst.comp γ.continuous_extend
  have hzero : f 0 = -1 := by simp [f]
  have hone : f 1 = 1 := by simp [f]
  have hmem : (0 : ℝ) ∈ Icc (f 0) (f 1) := by simp [hzero,hone]
  obtain ⟨r,hr,eq⟩ := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1)
    hf.continuousOn hmem
  have h := hγ ⟨r,hr⟩
  apply h
  change (γ ⟨r,hr⟩).1 = 0
  exact congrArg (fun p : PairPoint => p.1) (γ.extend_extends' ⟨r,hr⟩) ▸ eq

#print axioms exact_hit
#print axioms normal_columns
#print axioms parallel_track_nonvacuous
#print axioms connected_wall_countertest
end ParallelTrackReference
end Poincare4D.H3X
