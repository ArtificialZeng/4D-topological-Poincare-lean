import CollarInjTarget
import DifferentialGeometry.Topology.Homotopy.SphereFilling

/-! **Leaf B** (`sourceMeridianNullTarget`): every normal circle of the actual joint pushoff at a non-centre point of a
depth-1 source disk is null-homotopic in `T₃ − C₁₋₂`.

1. The source disk minus the hole centres is path-connected. The plane minus finitely many points is
   path-connected, and the radial retraction onto the closed disk keeps paths off the centres, because the centres
   are interior.
2. Sliding the base point along such a path to `meridianBase = 2i`, while moving the radius to `meridianRadius`,
   is a homotopy of circle maps inside `T₃ − C₁₋₂`. Off the centres and off the zero section, the joint pushoff
   avoids the child core (`pushOff_eq_core_iff`), hence all of `C₁₋₂` (`child_point_not_mem_lowSpine`).
3. At the end of the slide, the circle is literally the second-core meridian, which bounds a disk by CP2
   (`lemma41_meridian_filling`, claude `160623043`, consumed). -/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualLowSpinePi1Proof
open Set Topology Function Metric unitInterval
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open CassonDesignRealization.ArbitraryTree.InfiniteCorrected (BlockUnion blockIn)
open ThreeStageMeridian
open GlobalSelfPlumbing (Plane Ambient normalRadius)
open FiniteKinkCore (SourceDisk sourceCenter)

/-- The radial retraction of the plane onto the closed disk of radius `R`. -/
def diskRetract (R : ℝ) (z : Plane) : Plane := if ‖z‖ ≤ R then z else (R / ‖z‖ : ℝ) • z

theorem continuous_diskRetract {R : ℝ} (hR : 0 < R) : Continuous (diskRetract R) := by
  refine continuous_if_le continuous_norm continuous_const continuousOn_id ?_ ?_
  · refine ContinuousOn.smul (ContinuousOn.div continuousOn_const continuous_norm.continuousOn ?_) continuousOn_id
    intro z hz
    exact (lt_of_lt_of_le hR hz).ne'
  · intro z hz
    rw [hz, div_self hR.ne', one_smul]

theorem diskRetract_of_le {R : ℝ} {z : Plane} (h : ‖z‖ ≤ R) : diskRetract R z = z := ite_eq_left h

theorem norm_diskRetract_of_lt {R : ℝ} (hR : 0 < R) {z : Plane} (h : R < ‖z‖) : ‖diskRetract R z‖ = R := by
  rw [diskRetract, ite_eq_right (not_le.mpr h), norm_smul, Real.norm_of_nonneg (div_nonneg hR.le (norm_nonneg _)),
    div_mul_cancel₀ _ (lt_trans hR h).ne']

theorem norm_diskRetract_le {R : ℝ} (hR : 0 < R) (z : Plane) : ‖diskRetract R z‖ ≤ R := by
  by_cases h : ‖z‖ ≤ R
  · rw [diskRetract_of_le h]; exact h
  · rw [norm_diskRetract_of_lt hR (lt_of_not_ge h)]

/-- The source disk minus the hole centres is path-connected. -/
theorem exists_source_path {n : ℕ} (x x' : SourceDisk n) (hx : ∀ a, x ≠ sourceCenter a)
    (hx' : ∀ a, x' ≠ sourceCenter a) : ∃ γ : Path x x', ∀ t a, γ t ≠ sourceCenter a := by
  let s : Set Plane := range fun a : FiniteKinkPorts.Label n => (sourceCenter a : Plane)
  have hs : s.Countable := (Set.finite_range _).countable
  have hrank : 1 < Module.rank ℝ Plane := by
    rw [Complex.rank_real_complex]
    norm_num
  have hcomp := hs.isPathConnected_compl_of_one_lt_rank hrank
  have hnot : ∀ y : SourceDisk n, (∀ a, y ≠ sourceCenter a) → (y : Plane) ∈ sᶜ := by
    rintro y hy ⟨a, ha⟩
    exact hy a (Subtype.ext ha.symm)
  obtain ⟨p, hp⟩ := (hcomp.joinedIn _ (hnot x hx) _ (hnot x' hx')).exists_path
  have hR : 0 < FiniteKinkPorts.outerRadius n := FiniteKinkPorts.outerRadius_pos n
  let q : I → SourceDisk n := fun t =>
    ⟨diskRetract (FiniteKinkPorts.outerRadius n) (p t), mem_closedBall_zero_iff.mpr (norm_diskRetract_le hR _)⟩
  have hq : Continuous q := ((continuous_diskRetract hR).comp p.continuous).subtype_mk _
  let γ : Path x x' :=
    { toFun := q
      continuous_toFun := hq
      source' := Subtype.ext (by
        change diskRetract _ (p 0) = _
        rw [p.source, diskRetract_of_le (mem_closedBall_zero_iff.mp x.2)])
      target' := Subtype.ext (by
        change diskRetract _ (p 1) = _
        rw [p.target, diskRetract_of_le (mem_closedBall_zero_iff.mp x'.2)]) }
  refine ⟨γ, ?_⟩
  intro t a he
  have hval : diskRetract (FiniteKinkPorts.outerRadius n) (p t) = (sourceCenter a : Plane) :=
    congrArg Subtype.val he
  by_cases h : ‖p t‖ ≤ FiniteKinkPorts.outerRadius n
  · rw [diskRetract_of_le h] at hval
    exact hp t ⟨a, hval.symm⟩
  · have h1 := norm_diskRetract_of_lt hR (lt_of_not_ge h)
    rw [hval] at h1
    exact (FiniteKinkCore.sourceCenter_interior a).ne h1

/-- Off the centres and off the zero section, the joint pushoff of a depth-1 block avoids `C₁₋₂`. -/
theorem jointPush_mem (T : LevelTree) (v : Vertex T 1) (y : SourceDisk (T.kinkCount 1 v))
    (hy : ∀ a, y ≠ sourceCenter a) (w : GlobalPlumbingPushOff.NormalDisk) (hw : (w : Plane) ≠ 0) :
    blockIn T 1 v (FiniteNormalPushOff.jointPush (T.sign 1 v) (y, w)) ∈ threeStagePrefix T \ lowSpine T := by
  refine ⟨childBlock_mem_prefix T v _, child_point_not_mem_lowSpine T v _ ?_⟩
  rw [← FiniteKinkRetraction.range_coreDisk]
  rintro ⟨y', hy'⟩
  obtain ⟨a, ha, -⟩ := (FiniteNormalPushOff.pushOff_eq_core_iff (T.sign 1 v) w hw y y').mp hy'.symm
  exact hy a ha

theorem normalCirclePoint_ne_zero {r : ℝ} (hr0 : 0 < r) (hr : r ≤ normalRadius) (u : sphere (0 : ℂ) 1) :
    (normalCirclePoint r hr0.le hr u : Plane) ≠ 0 := by
  change r • (u : ℂ) ≠ 0
  refine smul_ne_zero hr0.ne' ?_
  intro h
  have h1 := mem_sphere_zero_iff_norm.mp u.2
  rw [h, norm_zero] at h1
  exact zero_ne_one h1

theorem continuous_normalCirclePoint {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ normalRadius) :
    Continuous (normalCirclePoint r hr0 hr) :=
  (continuous_subtype_val.const_smul r).subtype_mk _

/-- The joint pushoff circle of radius `r` at a non-centre source point, as a loop of `T₃ − C₁₋₂`. -/
def sourceCircle (T : LevelTree) (v : Vertex T 1) (y : SourceDisk (T.kinkCount 1 v))
    (hy : ∀ a, y ≠ sourceCenter a) (r : ℝ) (hr0 : 0 < r) (hr : r ≤ normalRadius) :
    C(sphere (0 : ℂ) 1, ThreeStageLowSpineComplement T) :=
  ⟨fun u => ⟨_, jointPush_mem T v y hy _ (normalCirclePoint_ne_zero hr0 hr u)⟩,
    ((blockIn T 1 v).continuous.comp ((FiniteNormalPushOff.jointPush _).continuous.comp
      (continuous_const.prodMk (continuous_normalCirclePoint hr0.le hr)))).subtype_mk _⟩

theorem meridianRadius_pos : (0 : ℝ) < meridianRadius := by
  norm_num [meridianRadius, GlobalSelfPlumbing.normalRadius]

theorem meridianRadius_le : meridianRadius ≤ normalRadius := by
  norm_num [meridianRadius, GlobalSelfPlumbing.normalRadius]

/-- `meridianBase = 2i` as a point of the source disk. -/
def meridianSource (n : ℕ) : SourceDisk n :=
  ⟨meridianBase, (meridianBase_mem n).1⟩

theorem meridianSource_ne (n : ℕ) (a : FiniteKinkPorts.Label n) : meridianSource n ≠ sourceCenter a := by
  intro h
  have hv := congrArg Subtype.val h
  change meridianBase = FiniteKinkPorts.center a at hv
  have him := congrArg Complex.im hv
  simp [meridianBase, FiniteKinkPorts.center] at him

/-- At the meridian base, the source circle of radius `meridianRadius` IS the second-core meridian. -/
theorem sourceCircle_meridian (T : LevelTree) (v : Vertex T 1) :
    sourceCircle T v (meridianSource _) (meridianSource_ne _) meridianRadius meridianRadius_pos
      meridianRadius_le = secondCoreMeridian T v := by
  ext u
  change blockIn T 1 v (FiniteNormalPushOff.jointPush (T.sign 1 v) (meridianSource _, _)) = meridianPoint T v u
  have hpiece : (meridianSource (T.kinkCount 1 v), normalCirclePoint meridianRadius meridianRadius_pos.le
      meridianRadius_le u) ∈ FiniteNormalPushOff.jointPiece (T.kinkCount 1 v) none := meridianBase_mem _
  rw [FiniteNormalPushOff.jointPush_on_piece (T.sign 1 v) none ⟨_, hpiece⟩]
  rfl

/-- **Leaf B, proved.** -/
theorem sourceMeridianNullTarget_holds : sourceMeridianNullTarget := by
  intro T hT v x hx r hr0 hr
  refine ⟨sourceCircle T v x hx r hr0 hr, fun _ => rfl, ?_⟩
  obtain ⟨γ, hγ⟩ := exists_source_path x (meridianSource _) hx (meridianSource_ne _)
  let ρ : I → ℝ := fun s => (1 - (s : ℝ)) * r + (s : ℝ) * meridianRadius
  have hρ0 : ∀ s, 0 < ρ s := fun s => by
    have h0 := s.2.1
    have h1 := s.2.2
    rcases eq_or_lt_of_le h1 with h | h
    · simp only [ρ, h, sub_self, zero_mul, zero_add, one_mul]; exact meridianRadius_pos
    · have : 0 < 1 - (s : ℝ) := by linarith
      have := mul_pos this hr0
      have := mul_nonneg h0 meridianRadius_pos.le
      simp only [ρ]; linarith
  have hρ1 : ∀ s, ρ s ≤ normalRadius := fun s => by
    have h0 := s.2.1
    have h1 := s.2.2
    have hm := meridianRadius_le
    simp only [ρ]; nlinarith
  have hcont : Continuous fun p : I × sphere (0 : ℂ) 1 =>
      FiniteNormalPushOff.jointPush (T.sign 1 v)
        (γ p.1, normalCirclePoint (ρ p.1) (hρ0 p.1).le (hρ1 p.1) p.2) := by
    refine (FiniteNormalPushOff.jointPush _).continuous.comp ((γ.continuous.comp continuous_fst).prodMk ?_)
    refine Continuous.subtype_mk ?_ _
    exact ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul continuous_const |>.add
      ((continuous_subtype_val.comp continuous_fst).mul continuous_const)).smul
        (continuous_subtype_val.comp continuous_snd)
  let K : ContinuousMap.Homotopy (sourceCircle T v x hx r hr0 hr)
      (sourceCircle T v (meridianSource _) (meridianSource_ne _) meridianRadius meridianRadius_pos
        meridianRadius_le) :=
    { toFun := fun p => ⟨_, jointPush_mem T v (γ p.1) (hγ p.1) _ (normalCirclePoint_ne_zero (hρ0 p.1) (hρ1 p.1) p.2)⟩
      continuous_toFun := ((blockIn T 1 v).continuous.comp hcont).subtype_mk _
      map_zero_left := fun u => by
        apply Subtype.ext
        exact congrArg (fun q => blockIn T 1 v (FiniteNormalPushOff.jointPush (T.sign 1 v) q))
          (Prod.ext γ.source (Subtype.ext (by
            change ρ 0 • (u : ℂ) = r • (u : ℂ)
            simp [ρ])))
      map_one_left := fun u => by
        apply Subtype.ext
        exact congrArg (fun q => blockIn T 1 v (FiniteNormalPushOff.jointPush (T.sign 1 v) q))
          (Prod.ext γ.target (Subtype.ext (by
            change ρ 1 • (u : ℂ) = meridianRadius • (u : ℂ)
            simp [ρ]))) }
  obtain ⟨u, hu⟩ := lemma41_meridian_filling T hT v
  have hnull : (secondCoreMeridian T v).Nullhomotopic :=
    DifferentialGeometry.Topology.nullhomotopic_of_exists_continuous_closedBall zero_le_one
      ⟨u, ContinuousMap.ext fun z => hu z⟩
  obtain ⟨c, hc⟩ := hnull
  rw [← sourceCircle_meridian T v] at hc
  have hK : ContinuousMap.Homotopic (sourceCircle T v x hx r hr0 hr)
      (sourceCircle T v (meridianSource _) (meridianSource_ne _) meridianRadius meridianRadius_pos
        meridianRadius_le) := ⟨K⟩
  exact ⟨c, hK.trans hc⟩

end Poincare4D.ActualLowSpinePi1Proof

#print axioms Poincare4D.ActualLowSpinePi1Proof.sourceMeridianNullTarget_holds
