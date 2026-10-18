import Poincare4D.Freedman.Casson.FiniteCancellation.LocalizedParentEmbedding

/-! The actual finite parent is covered by the compact localized single-kink
blocks and the remaining planar host. The range test reads every outside
representative in the ORIGINAL quotient; no decomposition certificate is assumed. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.CassonDesignRealization.ArbitraryFinite
open Set Metric Topology Function
open DifferentialGeometry.Topology GlobalSelfPlumbing
variable {n : ℕ}

/-- The host is the actual outside piece with the open block disks removed. -/
def hostSet (n : ℕ) : Set (FiniteKinkPorts.Outside n) :=
  {p | ∀ k : Fin n, 7 / 4 ≤ dist (p.1 : Plane) (FiniteKinkGeneratorTubes.blockCenter k)}

theorem isClosed_hostSet (n : ℕ) : IsClosed (hostSet n) := by
  simp only [hostSet, ofPred_forall]
  exact isClosed_iInter (fun k => isClosed_le continuous_const
    ((continuous_subtype_val.comp continuous_fst).dist continuous_const))

instance compactHost (n : ℕ) : CompactSpace (hostSet n) :=
  isCompact_iff_compactSpace.mp (isClosed_hostSet n).isCompact

/-- The retained host is embedded in the same finite parent quotient. -/
def hostIn (sign : Fin n → Bool) : C(hostSet n, FiniteKinkPlumbing.Space sign) :=
  ⟨fun p => FiniteKinkPlumbing.outsideInclusion sign p,
    (FiniteKinkPlumbing.isClosedEmbedding_outsideInclusion sign).continuous.comp continuous_subtype_val⟩

theorem isClosedEmbedding_hostIn (sign : Fin n → Bool) : IsClosedEmbedding (hostIn sign) :=
  (FiniteKinkPlumbing.isClosedEmbedding_outsideInclusion sign).comp
    (isClosed_hostSet n).isClosedEmbedding_subtypeVal

/-- Exact surjectivity onto the whole compact planar block, with the complete
normal disk fixed. The inverse is the explicit radial inverse and translation. -/
theorem blockOutside_range_iff (k : Fin n) (p : FiniteKinkPorts.Outside n) :
    p ∈ range (blockOutside k) ↔
      dist (p.1 : Plane) (FiniteKinkGeneratorTubes.blockCenter k) ≤ 7 / 4 := by
  constructor
  · rintro ⟨q,rfl⟩
    exact blockBase_mem_disk k (mem_closedBall_zero_iff.mp q.1.property.1)
  · intro hp
    let z : Plane := smallRadial.symm ((FiniteKinkGeneratorTubes.translation k).symm p.1)
    have he : blockBase k z = p.1 := by
      change FiniteKinkGeneratorTubes.translation k (smallRadial
        (smallRadial.symm ((FiniteKinkGeneratorTubes.translation k).symm p.1))) = p.1
      rw [Homeomorph.apply_symm_apply, Homeomorph.apply_symm_apply]
    have hn : ‖z‖ ≤ 3 := by
      apply (smallRadial_norm_le_iff z).mp
      change ‖smallRadial (smallRadial.symm ((FiniteKinkGeneratorTubes.translation k).symm p.1))‖ ≤ _
      rw [Homeomorph.apply_symm_apply]
      change ‖-FiniteKinkGeneratorTubes.blockCenter k + (p.1 : Plane)‖ ≤ _
      simpa [dist_eq_norm, sub_eq_add_neg, add_comm] using hp
    have hz : z ∈ outsideBase := by
      apply CoreFramedTubeBridge.SingleKink.global_base_iff z |>.mpr
      refine ⟨hn, fun b hb => ?_⟩
      apply p.1.property.2
      refine mem_iUnion.mpr ⟨(k,b), ?_⟩
      rw [← he]
      apply (FiniteKinkGeneratorTubes.translation_mem_same_hole_iff k b (smallRadial z)).mpr
      exact (smallRadial_mem_hole_iff b z).mpr hb
    refine ⟨(⟨z,hz⟩,p.2), ?_⟩
    exact Prod.ext (Subtype.ext he) rfl

/-- The same exact radius test after passing through every quotient
representative, including possible local/outside port collisions. -/
theorem outside_mem_block_iff (sign : Fin n → Bool) (k : Fin n)
    (p : FiniteKinkPorts.Outside n) :
    FiniteKinkPlumbing.outsideInclusion sign p ∈ range (block sign k) ↔
      dist (p.1 : Plane) (FiniteKinkGeneratorTubes.blockCenter k) ≤ 7 / 4 := by
  constructor
  · rintro ⟨x,hx⟩
    revert hx
    refine Quot.inductionOn x ?_
    intro x hx
    cases x with
    | inl q =>
      obtain ⟨⟨⟨j,b⟩,w⟩,ha,hp⟩ :=
        (adjunction_cell_eq_lower_iff (FiniteKinkPlumbing.localPorts sign)
          FiniteKinkPorts.outsidePort (FiniteKinkPorts.injective_outsidePort n) ⟨k,q⟩ p).mp hx
      have hj : j = k := congrArg Sigma.fst ha
      subst j
      apply (blockOutside_range_iff k p).mp
      exact ⟨outsidePorts (b,w), (blockOutside_port k (b,w)).trans hp⟩
    | inr q =>
      apply (blockOutside_range_iff k p).mp
      exact ⟨q, (FiniteKinkPlumbing.isClosedEmbedding_outsideInclusion sign).injective hx⟩
  · intro hp
    obtain ⟨q,hq⟩ := (blockOutside_range_iff k p).mpr hp
    exact ⟨outsideInclusion (sign k) q, by rw [block_outside,hq]⟩

/-- The actual parent is the union of the retained host and the complete
single-kink quotient blocks, for arbitrary finite n and arbitrary signs. -/
theorem host_blocks_cover (sign : Fin n → Bool) :
    range (hostIn sign) ∪ ⋃ k, range (block sign k) = univ := by
  apply eq_univ_of_forall
  intro x
  induction x using Quot.ind with
  | mk x =>
    cases x with
    | inl q =>
      rcases q with ⟨k,q⟩
      exact Or.inr (mem_iUnion.mpr ⟨k,⟨localInclusion (sign k) q,rfl⟩⟩)
    | inr p =>
      by_cases hp : p ∈ hostSet n
      · exact Or.inl ⟨⟨p,hp⟩,rfl⟩
      · have hh : ∃ k : Fin n, dist (p.1 : Plane) (FiniteKinkGeneratorTubes.blockCenter k) < 7 / 4 := by
          simpa only [hostSet, mem_ofPred_eq, not_forall, not_le] using hp
        obtain ⟨k,hk⟩ := hh
        exact Or.inr (mem_iUnion.mpr ⟨k,(outside_mem_block_iff sign k p).mpr hk.le⟩)

/-- Every host/block overlap lies on its exact physical circular interface,
not on a normal rim or a local plumbing face. -/
theorem host_overlap_radius (sign : Fin n → Bool) (k : Fin n) (p : hostSet n)
    (hp : hostIn sign p ∈ range (block sign k)) :
    dist (p.val.1 : Plane) (FiniteKinkGeneratorTubes.blockCenter k) = 7 / 4 :=
  le_antisymm ((outside_mem_block_iff sign k p.val).mp hp) (p.property k)

/-- The original retained outer torus is in the host, so the local replacement
interfaces are disjoint from the entire original attaching marking. -/
theorem outerMark_mem_host (p : FiniteKinkPorts.OuterTorus n) :
    FiniteKinkPorts.outerMark p ∈ hostSet n := by
  intro k
  have ht := dist_triangle (0 : Plane) (FiniteKinkGeneratorTubes.blockCenter k) (p.1 : Plane)
  have hc : dist (0 : Plane) (FiniteKinkGeneratorTubes.blockCenter k) = 4 * (k.val : ℝ) := by
    rw [dist_zero_left,FiniteKinkGeneratorTubes.blockCenter,Complex.norm_real,
      Real.norm_eq_abs,abs_of_nonneg]
    exact mul_nonneg (by norm_num) (Nat.cast_nonneg k.val)
  have hp : dist (0 : Plane) (p.1 : Plane) = FiniteKinkPorts.outerRadius n := by
    rw [dist_zero_left,mem_sphere_zero_iff_norm.mp p.1.property]
  rw [hc,hp,dist_comm (FiniteKinkGeneratorTubes.blockCenter k)] at ht
  have hk : (k.val : ℝ) + 1 ≤ n := by exact_mod_cast k.isLt
  change 7 / 4 ≤ dist (p.1 : Plane) (FiniteKinkGeneratorTubes.blockCenter k)
  dsimp [FiniteKinkPorts.outerRadius] at ht
  linarith

end Poincare4D.CassonDesignRealization.ArbitraryFinite
