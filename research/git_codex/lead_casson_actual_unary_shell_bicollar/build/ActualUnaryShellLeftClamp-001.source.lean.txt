import ActualUnaryShellRightClamp

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

namespace Poincare4D.ActualFrontier
open Set Topology Metric Function
open scoped unitInterval
open FiniteBranchingPlumbingTower (LevelTree)
open CassonGeometricControl (End)
open ActualSignedRamifiedDesignBridge (Parameters)

private def leftChildSet (T : LevelTree) (b : End T) (d e : ℕ)
    (W : UnaryShellRadialWindow T b (d+e)) : Set (unaryShellCoverLeft T b d e W) :=
  {x | x.val.val ∈ signedTube T b (d+e+1)}

private def leftChildRaw (T : LevelTree) (b : End T) (d e : ℕ) (W : UnaryShellRadialWindow T b (d+e)) :
    C(leftChildSet T b d e W,unaryRawRadialGuard T b (d+e)) :=
  shellRadialInverse T b (d+e)
    ⟨fun x => x.val.val.val,continuous_subtype_val.comp
      (continuous_subtype_val.comp continuous_subtype_val)⟩
    (fun x => unaryShellRadialChart_child_range T b (d+e) W.unary x.property)

private theorem leftChildRaw_read (T : LevelTree) (b : End T) (d e : ℕ)
    (W : UnaryShellRadialWindow T b (d+e)) (x : leftChildSet T b d e W) :
    unaryShellRadialChart T b (d+e) (leftChildRaw T b d e W x) = x.val.val.val :=
  shellRadialInverse_read T b _ _ _ x

private theorem leftChildRaw_bounds (T : LevelTree) (b : End T) (d e : ℕ)
    (W : UnaryShellRadialWindow T b (d+e)) (x : leftChildSet T b d e W) :
    W.lower < ‖(leftChildRaw T b d e W x).val.2‖ ∧ ‖(leftChildRaw T b d e W x).val.2‖ ≤ 2 := by
  constructor
  · apply lt_of_not_ge
    intro hn
    apply x.val.property
    rw [← leftChildRaw_read T b d e W x]
    exact (unaryShellRadialChart_mem_closedDisk_iff T b _ _ _).mpr hn
  · apply (unaryShellRadialChart_child_iff T b _ W.unary _).mp
    rw [leftChildRaw_read]
    exact x.property

private theorem leftChildMove_bounds (T : LevelTree) (b : End T) (d e : ℕ)
    (W : UnaryShellRadialWindow T b (d+e)) (t : unitInterval) (x : leftChildSet T b d e W) :
    W.lower < ‖(rawInterpolateToRim t (leftChildRaw T b d e W x).val).2‖ ∧
      ‖(rawInterpolateToRim t (leftChildRaw T b d e W x).val).2‖ ≤ 2 := by
  have hp := leftChildRaw_bounds T b d e W x
  have h := rawInterpolateToRim_radius_between t (leftChildRaw T b d e W x).val
    (W.lower_pos.trans hp.1)
  exact ⟨(lt_min hp.1 W.lower_lt).trans_le h.1,h.2.trans (max_eq_right hp.2).le⟩

private def leftChildAt (T : LevelTree) (b : End T) (d e : ℕ)
    (W : UnaryShellRadialWindow T b (d+e)) (t : unitInterval) (x : leftChildSet T b d e W) :
    unaryRawRadialGuard T b (d+e) :=
  ⟨rawInterpolateToRim t (leftChildRaw T b d e W x).val,W.upper_inside
    ((leftChildMove_bounds T b d e W t x).2.trans W.upper_lt.le)⟩

private def leftChildMotion (T : LevelTree) (b : End T) (d e : ℕ)
    (W : UnaryShellRadialWindow T b (d+e)) :
    C(unitInterval × leftChildSet T b d e W,unaryShellCoverLeft T b d e W) :=
  ⟨fun p => ⟨⟨unaryShellRadialChart T b (d+e) (leftChildAt T b d e W p.1 p.2),
      unaryShellChart_mem_total_of_outside_lower T b d e W _
        (leftChildMove_bounds T b d e W p.1 p.2).1.le⟩,
      fun h => (not_le_of_gt (leftChildMove_bounds T b d e W p.1 p.2).1)
        ((unaryShellRadialChart_mem_closedDisk_iff T b _ _ _).mp h)⟩,by
    let f : unitInterval × leftChildSet T b d e W → unitInterval × rawPositiveRadius :=
      fun p => (p.1,⟨(leftChildRaw T b d e W p.2).val,
        W.lower_pos.trans (leftChildRaw_bounds T b d e W p.2).1⟩)
    have hf : Continuous f := continuous_fst.prodMk
      ((continuous_subtype_val.comp ((leftChildRaw T b d e W).continuous.comp continuous_snd)).subtype_mk _)
    have h := (continuous_rawInterpolateToRim.comp hf).subtype_mk
      (fun p => (leftChildAt T b d e W p.1 p.2).property)
    exact (((unaryShellRadialChart T b (d+e)).continuous.comp h).subtype_mk _).subtype_mk _⟩

private theorem leftChildMotion_fixed_if_rim (T : LevelTree) (b : End T) (d e : ℕ)
    (W : UnaryShellRadialWindow T b (d+e)) (t : unitInterval) (x : leftChildSet T b d e W)
    (hx : x.val.val.val ∈ signedFiniteShell T b d e) :
    leftChildMotion T b d e W (t,x) = x.val := by
  let p := leftChildRaw T b d e W x
  have hp : ‖p.val.2‖ = 2 := by
    apply le_antisymm (leftChildRaw_bounds T b d e W x).2
    by_contra h
    apply hx.2
    rw [← leftChildRaw_read T b d e W x]
    exact (unaryShellRadialChart_childInterior_iff T b _ W.unary p).mpr (lt_of_not_ge h)
  apply Subtype.ext
  apply Subtype.ext
  change unaryShellRadialChart T b (d+e) (leftChildAt T b d e W t x) = x.val.val.val
  rw [show leftChildAt T b d e W t x = p from Subtype.ext (rawInterpolateToRim_fixed t _ hp)]
  exact leftChildRaw_read T b d e W x

private def leftMotion (T : LevelTree) (b : End T) (d e : ℕ)
    (W : UnaryShellRadialWindow T b (d+e))
    (p : unitInterval × unaryShellCoverLeft T b d e W) : unaryShellCoverLeft T b d e W := by
  classical
  exact if h : p.2 ∈ leftChildSet T b d e W then leftChildMotion T b d e W (p.1,⟨p.2,h⟩) else p.2

private theorem leftMotion_fixed_on_earlier (T : LevelTree) (b : End T) (d e : ℕ)
    (W : UnaryShellRadialWindow T b (d+e)) (p : unitInterval × unaryShellCoverLeft T b d e W)
    (h : p.2.val.val ∈ signedFiniteShell T b d e) :
    leftMotion T b d e W p = p.2 := by
  unfold leftMotion
  split
  · rename_i hp
    exact leftChildMotion_fixed_if_rim T b d e W p.1 ⟨p.2,hp⟩ h
  · rfl

private theorem continuous_leftMotion (T : LevelTree) (b : End T) (d e : ℕ)
    (W : UnaryShellRadialWindow T b (d+e)) : Continuous (leftMotion T b d e W) := by
  let Z := unitInterval × unaryShellCoverLeft T b d e W
  let A : Set Z := {p | p.2.val.val ∈ signedFiniteShell T b d e}
  let B : Set Z := Prod.snd ⁻¹' leftChildSet T b d e W
  have hc : Continuous (fun p : Z => p.2.val.val) :=
    continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd)
  have hAc : IsClosed A := ((signedTube_compact T b d).isClosed.sdiff isOpen_interior).preimage hc
  have hBc : IsClosed B := (signedTube_compact T b (d+e+1)).isClosed.preimage hc
  have ha : ContinuousOn (leftMotion T b d e W) A :=
    continuous_snd.continuousOn.congr (fun p hp => leftMotion_fixed_on_earlier T b d e W p hp)
  have hb : ContinuousOn (leftMotion T b d e W) B := by
    rw [continuousOn_iff_continuous_domRestrict]
    let f : B → unitInterval × leftChildSet T b d e W :=
      fun p => (p.val.1,⟨p.val.2,p.property⟩)
    have hf : Continuous f := (continuous_fst.comp continuous_subtype_val).prodMk
      ((continuous_snd.comp continuous_subtype_val).subtype_mk _)
    apply ((leftChildMotion T b d e W).continuous.comp hf).congr
    intro p
    have hp : p.val.2 ∈ leftChildSet T b d e W := p.property
    simp only [Set.domRestrict_apply,leftMotion,dite_eq_left hp]
    rfl
  apply continuousOn_univ.mp ((ha.union_of_isClosed hb hAc hBc).mono ?_)
  intro p _
  have hEq := congrArg (fun K : Set Parameters => p.2.val.val ∈ K) (signedFiniteShell_succ T b d e)
  have hp := hEq.mp p.2.val.property
  rcases hp with h | h
  · exact Or.inl h
  · exact Or.inr h.1

/-- The exact left enlargement retracts onto the original finite shell
union. The outer part is fixed and the inner extension moves radially. -/
def unaryShellLeftClamp (T : LevelTree) (b : End T) (d e : ℕ)
    (W : UnaryShellRadialWindow T b (d+e)) :
    C(unitInterval × unaryShellCoverLeft T b d e W,unaryShellCoverLeft T b d e W) :=
  ⟨leftMotion T b d e W,continuous_leftMotion T b d e W⟩

theorem unaryShellLeftClamp_fixed (T : LevelTree) (b : End T) (d e : ℕ)
    (W : UnaryShellRadialWindow T b (d+e)) (t : unitInterval)
    (x : unaryShellCoverLeft T b d e W) (hx : x.val.val ∈ signedFiniteShell T b d e) :
    unaryShellLeftClamp T b d e W (t,x) = x :=
  leftMotion_fixed_on_earlier T b d e W (t,x) hx

theorem unaryShellLeftClamp_zero (T : LevelTree) (b : End T) (d e : ℕ)
    (W : UnaryShellRadialWindow T b (d+e)) (x : unaryShellCoverLeft T b d e W) :
    unaryShellLeftClamp T b d e W (0,x) = x := by
  change leftMotion T b d e W (0,x) = x
  unfold leftMotion
  split
  · rename_i hx
    let y : leftChildSet T b d e W := ⟨x,hx⟩
    apply Subtype.ext
    apply Subtype.ext
    change unaryShellRadialChart T b (d+e) (leftChildAt T b d e W 0 y) = x.val.val
    rw [show leftChildAt T b d e W 0 y = leftChildRaw T b d e W y from
      Subtype.ext (rawInterpolateToRim_zero _),leftChildRaw_read]
  · rfl

theorem unaryShellLeftClamp_terminal (T : LevelTree) (b : End T) (d e : ℕ)
    (W : UnaryShellRadialWindow T b (d+e)) (x : unaryShellCoverLeft T b d e W) :
    (unaryShellLeftClamp T b d e W (1,x)).val.val ∈ signedFiniteShell T b d e := by
  change (leftMotion T b d e W (1,x)).val.val ∈ _
  unfold leftMotion
  split
  · rename_i hx
    let y : leftChildSet T b d e W := ⟨x,hx⟩
    let q := leftChildAt T b d e W 1 y
    have hq : ‖q.val.2‖ = 2 := rawInterpolateToRim_terminal _
      (W.lower_pos.trans (leftChildRaw_bounds T b d e W y).1)
    change unaryShellRadialChart T b (d+e) q ∈ _
    refine ⟨signedTube_antitone T b (Nat.le_add_right d e)
      (interior_subset (unaryShellRadialChart_inside_parent T b _ q)),?_⟩
    intro h
    have hlt := (unaryShellRadialChart_childInterior_iff T b _ W.unary q).mp h
    exact (lt_irrefl (2 : ℝ)) (hq ▸ hlt)
  · rename_i hx
    have hEq := congrArg (fun K : Set Parameters => x.val.val ∈ K) (signedFiniteShell_succ T b d e)
    have h := hEq.mp x.val.property
    exact h.resolve_right (fun h => hx h.1)

end Poincare4D.ActualFrontier
