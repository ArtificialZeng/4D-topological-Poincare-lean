import ActualWholeChildCaps

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096

namespace Poincare4D.CassonDesignRealization.ArbitraryTree
open Set Metric Topology FiniteBranchingPlumbingTower GlobalSelfPlumbing
open ArbitraryFinite (CompactHandle finitePair)
open FiniteKinkPorts (outerRadius outerRadius_pos)
open ActualSignedRamifiedDesignBridge (unglued childPoint boundarySet
  finitePair_childPoint_mem_boundary_iff)

theorem actualCap_normalRim_iff {n : ℕ} (sign : Fin n → Bool)
    (k : Fin n) (q : ℕ) (x : CompactHandle q) (hx : x ∈ unglued q) :
    ‖((cap sign k q x).2 : ℂ)‖ = normalRadius ↔ ‖(x.2 : ℂ)‖ = normalRadius := by
  have hb : ‖((cap sign k q x).1 : ℂ)‖ < outerRadius n :=
    range_cap_subset_unglued sign k q (mem_range_self x)
  have hx' : ‖((CassonMarkedFamily.Arbitrary.baseRescale q x).1 : ℂ)‖ < outerRadius 0 :=
    (baseRescale_mem_unglued_iff q x).mpr hx
  have h := finitePair_childPoint_mem_boundary_iff sign k hx'
  rw [← cap_eq_childPoint_rescale sign k q x, baseRescale_normal q x] at h
  change (‖((cap sign k q x).1 : ℂ)‖ = outerRadius n ∨
    ‖((cap sign k q x).2 : ℂ)‖ = normalRadius) ↔ ‖(x.2 : ℂ)‖ = normalRadius at h
  simpa only [hb.ne, false_or] using h

/-- The root positive rim has strict base coordinate and full normal radius. -/
def actualRootPositiveRim (T : LevelTree) : Set (RootHandle T) :=
  {x | x ∈ unglued (T.kinkCount 0 (rootVertex T)) ∧ ‖(x.2 : ℂ)‖ = normalRadius}

theorem actualNode_normalRim_iff (T : LevelTree) (d : ℕ) (v : Vertex T d)
    (x : NodeHandle T d v) (hx : x ∈ unglued (T.kinkCount d v)) :
    nodeEmbedding T d v x ∈ actualRootPositiveRim T ↔ ‖(x.2 : ℂ)‖ = normalRadius := by
  induction d with
  | zero =>
    have hv := rootVertex_unique T v
    subst v
    change (_ ∧ ‖(x.2 : ℂ)‖ = normalRadius) ↔ _
    exact and_iff_right hx
  | succ d ih =>
    let a := (T.children d v).1
    let k := (T.children d v).2
    let q := T.kinkCount (d+1) v
    let y := cap (T.sign d a) k q x
    have hy : y ∈ unglued (T.kinkCount d a) :=
      range_cap_subset_unglued (T.sign d a) k q (mem_range_self x)
    change nodeEmbedding T d a y ∈ actualRootPositiveRim T ↔ _
    exact (ih a y hy).trans (actualCap_normalRim_iff (T.sign d a) k q x hx)

theorem actualRegion_exists_rimPair (T : LevelTree) (d : ℕ) (v : Vertex T (d+1)) :
    ∃ x y : RootHandle T, x ∈ region T (d+1) v ∧ y ∈ region T (d+1) v ∧
      x ∈ actualRootPositiveRim T ∧ y ∈ actualRootPositiveRim T ∧ 0 < dist x y := by
  let q := T.kinkCount (d+1) v
  let b : closedBall (0 : ℂ) (outerRadius q) :=
    ⟨0, mem_closedBall_zero_iff.mpr (by simpa using (outerRadius_pos q).le)⟩
  let r : ℂ := (normalRadius : ℝ)
  have hr : 0 < normalRadius := by norm_num [normalRadius]
  have hp : ‖r‖ = normalRadius := by simp [r]
  have hm : ‖-r‖ = normalRadius := (norm_neg r).trans hp
  let p : NodeHandle T (d+1) v := (b, ⟨r, mem_closedBall_zero_iff.mpr hp.le⟩)
  let m : NodeHandle T (d+1) v := (b, ⟨-r, mem_closedBall_zero_iff.mpr hm.le⟩)
  have hb : ‖(b : ℂ)‖ < outerRadius q := by simpa [b] using outerRadius_pos q
  have hpm : p ≠ m := by
    intro h
    have h' : r = -r := congrArg (fun z : NodeHandle T (d+1) v => (z.2 : ℂ)) h
    have h'' : normalRadius = -normalRadius := by
      simpa [r] using congrArg Complex.re h'
    linarith
  refine ⟨nodeEmbedding T (d+1) v p, nodeEmbedding T (d+1) v m,
    mem_range_self p, mem_range_self m, ?_, ?_, ?_⟩
  · exact (actualNode_normalRim_iff T (d+1) v p hb).mpr hp
  · exact (actualNode_normalRim_iff T (d+1) v m hb).mpr hm
  · exact dist_pos.mpr ((isClosedEmbedding_nodeEmbedding T (d+1) v).injective.ne hpm)

/-- A fixed positive separation survives every self-homeomorphism fixing the root rim pointwise. -/
theorem actualRegion_fixed_rim_separation (T : LevelTree) (d : ℕ) (v : Vertex T (d+1)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ e : RootHandle T ≃ₜ RootHandle T,
      (∀ x ∈ actualRootPositiveRim T, e x = x) →
      ∃ x ∈ e '' region T (d+1) v, ∃ y ∈ e '' region T (d+1) v,
        x ∈ actualRootPositiveRim T ∧ y ∈ actualRootPositiveRim T ∧ ε ≤ dist x y := by
  obtain ⟨x, y, hx, hy, hxr, hyr, hxy⟩ := actualRegion_exists_rimPair T d v
  refine ⟨dist x y, hxy, fun e he => ?_⟩
  exact ⟨x, ⟨x, hx, he x hxr⟩, y, ⟨y, hy, he y hyr⟩, hxr, hyr, le_rfl⟩

/-- A full original cap cannot be put in an arbitrarily small closed ball
by a homeomorphism fixing its original root rim pointwise. -/
theorem actualRegion_no_relative_small_ball (T : LevelTree) (d : ℕ)
    (v : Vertex T (d+1)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ e : RootHandle T ≃ₜ RootHandle T,
      (∀ x ∈ actualRootPositiveRim T, e x = x) →
      ∀ c : RootHandle T, ¬ e '' region T (d+1) v ⊆ closedBall c ε := by
  obtain ⟨δ, hδ, h⟩ := actualRegion_fixed_rim_separation T d v
  refine ⟨δ / 3, by positivity, fun e he c hc => ?_⟩
  obtain ⟨x, hx, y, hy, _, _, hxy⟩ := h e he
  have hxc := mem_closedBall.mp (hc hx)
  have hyc := mem_closedBall.mp (hc hy)
  have h_triangle := dist_triangle x c y
  rw [dist_comm c y] at h_triangle
  linarith

/-- Fixing the root rim pointwise prevents moving the whole original
region away from the root rim. -/
theorem actualRegion_no_relative_interior (T : LevelTree) (d : ℕ)
    (v : Vertex T (d+1)) (e : RootHandle T ≃ₜ RootHandle T)
    (he : ∀ x ∈ actualRootPositiveRim T, e x = x) :
    ¬ e '' region T (d+1) v ⊆ (actualRootPositiveRim T)ᶜ := by
  obtain ⟨x, _, hx, _, hxr, _, _⟩ := actualRegion_exists_rimPair T d v
  exact fun h => h ⟨x, hx, he x hxr⟩ hxr

end Poincare4D.CassonDesignRealization.ArbitraryTree
