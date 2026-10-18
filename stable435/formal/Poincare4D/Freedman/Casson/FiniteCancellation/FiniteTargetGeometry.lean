import Poincare4D.Freedman.Casson.FiniteCancellation.FilledBlockDecomposition
import Poincare4D.Freedman.Casson.FiniteCancellation.HostNormalPhase

/-! The target of arbitrary-finite cancellation: the SAME original radius
outer disk bundle, covered by its planar host and actual separated physical
block disks. All range and interface tests are proved from the coordinates. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.CassonDesignRealization.ArbitraryFinite
open Set Metric Topology Function
open DifferentialGeometry.Topology GlobalSelfPlumbing
variable {n : ℕ}

/-- Removing the larger block disks already excludes every actual port hole. -/
theorem hostBase_mem_base (z : HostBase n) : z.val ∈ FiniteKinkPorts.outsideBase n := by
  refine ⟨mem_closedBall_zero_iff.mpr z.property.1, ?_⟩
  rintro h
  obtain ⟨⟨k,b⟩,hb⟩ := mem_iUnion.mp h
  have ht := dist_triangle z.val (FiniteKinkPorts.center (k,b))
    (FiniteKinkGeneratorTubes.blockCenter k)
  have hc : dist (FiniteKinkPorts.center (k,b)) (FiniteKinkGeneratorTubes.blockCenter k) = 1 := by
    rw [←FiniteKinkGeneratorTubes.center_formula,dist_eq_norm,add_sub_cancel_left,norm_center]
  rw [hc] at ht
  have hd := mem_ball.mp hb
  have hz := z.property.2 k
  norm_num [portRadius] at hd
  linarith

/-- Literal identification of the actual host, with its original topology,
with the pure planar host times the complete original normal disk. -/
def hostBaseCoordinates : hostSet n ≃ₜ HostBase n × closedBall (0 : Plane) normalRadius where
  toFun p := (⟨p.val.1, mem_closedBall_zero_iff.mp p.val.1.property.1, p.property⟩, p.val.2)
  invFun p := ⟨(⟨p.1,hostBase_mem_base p.1⟩,p.2),p.1.property.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun :=
    (((continuous_subtype_val.comp continuous_fst).comp continuous_subtype_val).subtype_mk _).prodMk
      (continuous_snd.comp continuous_subtype_val)
  continuous_invFun :=
    (((continuous_subtype_val.comp continuous_fst).subtype_mk _).prodMk continuous_snd).subtype_mk _

def hostTarget : C(hostSet n,CompactHandle n) :=
  ⟨fun p => (⟨p.val.1, p.val.1.property.1⟩,p.val.2),
    (((continuous_subtype_val.comp continuous_fst).comp continuous_subtype_val).subtype_mk _).prodMk
      (continuous_snd.comp continuous_subtype_val)⟩

theorem injective_hostTarget : Injective (hostTarget (n := n)) := by
  intro p q he
  apply Subtype.ext
  apply Prod.ext
  · apply Subtype.ext
    exact congrArg (fun v : CompactHandle n => (v.1 : Plane)) he
  · exact congrArg (fun v : CompactHandle n => v.2) he

theorem isClosedEmbedding_hostTarget : IsClosedEmbedding (hostTarget (n := n)) :=
  hostTarget.continuous.isClosedEmbedding injective_hostTarget

theorem hostTarget_range_iff (y : CompactHandle n) :
    y ∈ range (hostTarget (n := n)) ↔
      ∀ k : Fin n, 7 / 4 ≤ dist (y.1 : Plane) (FiniteKinkGeneratorTubes.blockCenter k) := by
  constructor
  · rintro ⟨p,rfl⟩
    exact p.property
  · intro hy
    let z : HostBase n := ⟨y.1,mem_closedBall_zero_iff.mp y.1.property,hy⟩
    exact ⟨hostBaseCoordinates.symm (z,y.2),rfl⟩

private theorem norm_innerBase_displacement (k : Fin n)
    (z : closedBall (0 : Plane) (FiniteKinkPorts.outerRadius 1)) :
    dist (innerBase k z) (FiniteKinkGeneratorTubes.blockCenter k) = (7 / 32 : ℝ) * ‖(z : Plane)‖ := by
  simp only [innerBase,dist_eq_norm,add_sub_cancel_left,norm_smul,
    Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<7/32)]

private theorem innerBase_mem_outer (k : Fin n)
    (z : closedBall (0 : Plane) (FiniteKinkPorts.outerRadius 1)) :
    innerBase k z ∈ closedBall (0 : Plane) (FiniteKinkPorts.outerRadius n) := by
  have hu : ‖(z : Plane)‖ ≤ 8 := by
    have hh := mem_closedBall_zero_iff.mp z.property
    norm_num [FiniteKinkPorts.outerRadius] at hh
    exact hh
  have hn : ‖FiniteKinkGeneratorTubes.blockCenter k‖ = 4 * (k.val : ℝ) := by
    rw [FiniteKinkGeneratorTubes.blockCenter,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg]
    exact mul_nonneg (by norm_num) (Nat.cast_nonneg k.val)
  have hk : (k.val : ℝ) + 1 ≤ n := by exact_mod_cast k.isLt
  have ht := norm_add_le (FiniteKinkGeneratorTubes.blockCenter k) ((7/32:ℝ) • (z : Plane))
  rw [hn,norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<7/32)] at ht
  apply mem_closedBall_zero_iff.mpr
  change ‖FiniteKinkGeneratorTubes.blockCenter k + (7/32:ℝ) • (z : Plane)‖ ≤ 4 * ((n : ℝ) + 1)
  linarith

/-- The actual physical block disk, with the original whole normal parameter. -/
def targetBlock (k : Fin n) : C(CompactHandle 1,CompactHandle n) :=
  ⟨fun p => (⟨innerBase k p.1,innerBase_mem_outer k p.1⟩,p.2),
    ((continuous_const.add ((continuous_subtype_val.comp continuous_fst).const_smul
      (7/32:ℝ))).subtype_mk _).prodMk continuous_snd⟩

theorem injective_targetBlock (k : Fin n) : Injective (targetBlock k) := by
  intro p q he
  apply Prod.ext
  · apply Subtype.ext
    have hh := congrArg (fun v : CompactHandle n => (v.1 : Plane)) he
    have hs : (7/32:ℝ) • (p.1 : Plane) = (7/32:ℝ) • (q.1 : Plane) := add_left_cancel hh
    exact (smul_right_injective (M := Plane) (by norm_num : (7/32:ℝ) ≠ 0)) hs
  · exact congrArg (fun v : CompactHandle n => v.2) he

theorem isClosedEmbedding_targetBlock (k : Fin n) : IsClosedEmbedding (targetBlock k) :=
  (targetBlock k).continuous.isClosedEmbedding (injective_targetBlock k)

theorem targetBlock_radius (k : Fin n) (p : CompactHandle 1) :
    dist ((targetBlock k p).1 : Plane) (FiniteKinkGeneratorTubes.blockCenter k) =
      (7/32:ℝ) * ‖(p.1 : Plane)‖ := norm_innerBase_displacement k p.1

theorem targetBlock_range_iff (k : Fin n) (y : CompactHandle n) :
    y ∈ range (targetBlock k) ↔
      dist (y.1 : Plane) (FiniteKinkGeneratorTubes.blockCenter k) ≤ 7 / 4 := by
  constructor
  · rintro ⟨p,rfl⟩
    rw [targetBlock_radius]
    have hp : ‖(p.1 : Plane)‖ ≤ 8 := by
      have hh := mem_closedBall_zero_iff.mp p.1.property
      norm_num [FiniteKinkPorts.outerRadius] at hh
      exact hh
    linarith
  · intro hy
    let u : Plane := (32/7:ℝ) • ((y.1 : Plane) - FiniteKinkGeneratorTubes.blockCenter k)
    have hu : u ∈ closedBall (0 : Plane) (FiniteKinkPorts.outerRadius 1) := by
      apply mem_closedBall_zero_iff.mpr
      dsimp only [u]
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<32/7)]
      rw [dist_eq_norm] at hy
      norm_num [FiniteKinkPorts.outerRadius]
      linarith
    refine ⟨(⟨u,hu⟩,y.2),Prod.ext (Subtype.ext ?_) rfl⟩
    change FiniteKinkGeneratorTubes.blockCenter k + (7/32:ℝ) • u = (y.1 : Plane)
    dsimp only [u]
    rw [smul_smul]
    norm_num

theorem disjoint_targetBlocks : Pairwise (fun k j : Fin n =>
    Disjoint (range (targetBlock k)) (range (targetBlock j))) := by
  intro k j hkj
  rw [disjoint_left]
  intro y hk hj
  exact disjoint_left.mp (disjoint_block_disks hkj)
    ((targetBlock_range_iff k y).mp hk) ((targetBlock_range_iff j y).mp hj)

/-- This is an actual cover of the whole original outer disk bundle. -/
theorem target_host_blocks_cover :
    range (hostTarget (n := n)) ∪ ⋃ k : Fin n, range (targetBlock k) = univ := by
  apply eq_univ_of_forall
  intro y
  by_cases hy : ∀k : Fin n, 7/4 ≤ dist (y.1 : Plane) (FiniteKinkGeneratorTubes.blockCenter k)
  · exact Or.inl ((hostTarget_range_iff y).mpr hy)
  · obtain ⟨k,hk⟩ : ∃k : Fin n, dist (y.1 : Plane) (FiniteKinkGeneratorTubes.blockCenter k) < 7/4 := by
      simpa only [not_forall,not_le] using hy
    exact Or.inr (mem_iUnion.mpr ⟨k,(targetBlock_range_iff k y).mpr hk.le⟩)

/-- Any target host/block collision is on the ENTIRE physical outer circle,
with no assumptions about the normal coordinate or its rim. -/
theorem target_overlap_norm (k : Fin n) (p : hostSet n) (q : CompactHandle 1)
    (he : hostTarget p = targetBlock k q) : ‖(q.1 : Plane)‖ = FiniteKinkPorts.outerRadius 1 := by
  have hk := (hostTarget_range_iff (targetBlock k q)).mp ⟨p,he⟩ k
  rw [targetBlock_radius] at hk
  have hq := mem_closedBall_zero_iff.mp q.1.property
  norm_num [FiniteKinkPorts.outerRadius] at hq ⊢
  linarith

def targetInnerHostPoint (k : Fin n) (p : FiniteKinkPorts.OuterTorus 1) : hostSet n :=
  hostBaseCoordinates.symm (innerHostPoint k p.1,p.2)

theorem targetInnerHostPoint_formula (k : Fin n) (p : FiniteKinkPorts.OuterTorus 1) :
    hostTarget (targetInnerHostPoint k p) =
      targetBlock k (⟨p.1,sphere_subset_closedBall p.1.property⟩,p.2) := rfl

/-- Full target overlap classification in the same original parameters. -/
theorem target_interface_iff (k : Fin n) (p : hostSet n) (q : CompactHandle 1) :
    hostTarget p = targetBlock k q ↔
      ∃z : sphere (0 : Plane) (FiniteKinkPorts.outerRadius 1),
        (q.1 : Plane) = z ∧ p = targetInnerHostPoint k (z,q.2) := by
  constructor
  · intro he
    let z : sphere (0 : Plane) (FiniteKinkPorts.outerRadius 1) :=
      ⟨q.1,mem_sphere_zero_iff_norm.mpr (target_overlap_norm k p q he)⟩
    refine ⟨z,rfl,?_⟩
    apply injective_hostTarget
    rw [targetInnerHostPoint_formula]
    exact he
  · rintro ⟨z,hz,rfl⟩
    rw [targetInnerHostPoint_formula]
    apply congrArg (targetBlock k)
    exact Prod.ext (Subtype.ext hz.symm) rfl

end Poincare4D.CassonDesignRealization.ArbitraryFinite
