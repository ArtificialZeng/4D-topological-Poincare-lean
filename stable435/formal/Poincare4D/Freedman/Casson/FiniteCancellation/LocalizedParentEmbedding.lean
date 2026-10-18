import Poincare4D.Freedman.Casson.FiniteCancellation.LocalizedKinkBlocks

/-! Actual compact single-plumbing copies in the original finite quotient.
The maps are defined on all quotient representatives, including every local
plumbing point. They agree with the old common chart on its entire domain. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.CassonDesignRealization.ArbitraryFinite
open Set Metric Topology Function
open DifferentialGeometry.Topology GlobalSelfPlumbing
variable {n : ℕ}

theorem injective_blockOutside (k : Fin n) : Injective (blockOutside k) := by
  intro p q h
  apply Prod.ext
  · apply Subtype.ext
    apply smallRadial.injective
    apply (FiniteKinkGeneratorTubes.translation k).injective
    exact congrArg (fun x : FiniteKinkPorts.Outside n => (x.1 : Plane)) h
  · exact congrArg (fun x : FiniteKinkPorts.Outside n => x.2) h

private def blockRepresentative (sign : Fin n → Bool) (k : Fin n) :
    LocalPatch (sign k) ⊕ Outside → FiniteKinkPlumbing.Space sign :=
  Sum.elim (FiniteKinkPlumbing.localInclusion sign k)
    (FiniteKinkPlumbing.outsideInclusion sign ∘ blockOutside k)

private theorem block_coherence (sign : Fin n → Bool) (k : Fin n) (a : Ports) :
    FiniteKinkPlumbing.localInclusion sign k (localPorts (sign k) a) =
      FiniteKinkPlumbing.outsideInclusion sign (blockOutside k (outsidePorts a)) := by
  rw [blockOutside_port]
  exact FiniteKinkPlumbing.port_coherence sign ⟨(k,a.1),a.2⟩

private theorem block_rel (sign : Fin n → Bool) (k : Fin n) (u v)
    (h : adjunctionRel (localPorts (sign k)) outsidePorts u v) :
    blockRepresentative sign k u = blockRepresentative sign k v := by
  rcases h with ⟨a,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩
  · exact block_coherence sign k a
  · exact (block_coherence sign k a).symm

/-- One entire original single plumbing is embedded as an actual compact
block of the given finite parent, with normal parameters unchanged. -/
def block (sign : Fin n → Bool) (k : Fin n) :
    C(Space (sign k), FiniteKinkPlumbing.Space sign) :=
  ⟨Quot.lift (blockRepresentative sign k) (block_rel sign k),
    continuous_adjunction_lift _ _ _ (continuous_sum_dom.mpr
      ⟨(FiniteKinkPlumbing.isClosedEmbedding_localInclusion sign k).continuous,
        (FiniteKinkPlumbing.isClosedEmbedding_outsideInclusion sign).continuous.comp
          (continuous_blockOutside k)⟩)⟩

@[simp] theorem block_local (sign : Fin n → Bool) (k : Fin n) (p : LocalPatch (sign k)) :
    block sign k (localInclusion (sign k) p) = FiniteKinkPlumbing.localInclusion sign k p := rfl

@[simp] theorem block_outside (sign : Fin n → Bool) (k : Fin n) (p : Outside) :
    block sign k (outsideInclusion (sign k) p) =
      FiniteKinkPlumbing.outsideInclusion sign (blockOutside k p) := rfl

private theorem reflect_mixed (sign : Fin n → Bool) (k : Fin n)
    (x : LocalPatch (sign k)) (p : Outside)
    (h : FiniteKinkPlumbing.localInclusion sign k x =
      FiniteKinkPlumbing.outsideInclusion sign (blockOutside k p)) :
    localInclusion (sign k) x = outsideInclusion (sign k) p := by
  obtain ⟨⟨⟨j,b⟩,q⟩,ha,hp⟩ :=
    (adjunction_cell_eq_lower_iff (FiniteKinkPlumbing.localPorts sign)
      FiniteKinkPorts.outsidePort (FiniteKinkPorts.injective_outsidePort n)
      ⟨k,x⟩ (blockOutside k p)).mp h
  have hkj : j = k := congrArg Sigma.fst ha
  subst j
  have hx : localPorts (sign k) (b,q) = x := eq_of_heq (Sigma.mk.inj ha).2
  have he : outsidePorts (b,q) = p := (injective_blockOutside k)
    ((blockOutside_port k (b,q)).trans hp)
  rw [←hx, ←he]
  exact innerPort_coherence (sign k) (b,q)

theorem injective_block (sign : Fin n → Bool) (k : Fin n) : Injective (block sign k) := by
  intro u v
  refine Quot.inductionOn u ?_
  intro u
  refine Quot.inductionOn v ?_
  intro v h
  cases u with
  | inl x =>
    cases v with
    | inl y =>
      exact congrArg (localInclusion (sign k))
        ((FiniteKinkPlumbing.isClosedEmbedding_localInclusion sign k).injective h)
    | inr p => exact reflect_mixed sign k x p h
  | inr p =>
    cases v with
    | inl x => exact (reflect_mixed sign k x p h.symm).symm
    | inr q =>
      exact congrArg (outsideInclusion (sign k)) ((injective_blockOutside k)
        ((FiniteKinkPlumbing.isClosedEmbedding_outsideInclusion sign).injective h))

theorem isClosedEmbedding_block (sign : Fin n → Bool) (k : Fin n) :
    IsClosedEmbedding (block sign k) := (block sign k).continuous.isClosedEmbedding
      (injective_block sign k)

private theorem port_mem_block_disk (k : Fin n) (a : Ports) :
    (FiniteKinkPorts.outsidePort ⟨(k,a.1),a.2⟩).1.val ∈
      closedBall (FiniteKinkGeneratorTubes.blockCenter k) (7 / 4) := by
  change dist (FiniteKinkPorts.center (k,a.1) + (a.2.1 : Plane))
    (FiniteKinkGeneratorTubes.blockCenter k) ≤ 7 / 4
  rw [← FiniteKinkGeneratorTubes.center_formula]
  simp only [dist_eq_norm, add_assoc, add_sub_cancel_left]
  have ht := norm_add_le (center a.1) (a.2.1 : Plane)
  rw [norm_center, mem_sphere_zero_iff_norm.mp a.2.1.property] at ht
  norm_num [portRadius] at ht
  linarith

private theorem blockOutside_ne_port (k j : Fin n) (hkj : k ≠ j) (p : Outside) (a : Ports) :
    blockOutside k p ≠ FiniteKinkPorts.outsidePort ⟨(j,a.1),a.2⟩ := by
  intro he
  have hk := blockBase_mem_disk k (mem_closedBall_zero_iff.mp p.1.property.1)
  have hj := port_mem_block_disk j a
  have hh : (blockOutside k p).1.val =
      (FiniteKinkPorts.outsidePort ⟨(j,a.1),a.2⟩).1.val := congrArg (fun q => q.1.val) he
  rw [←hh] at hj
  exact disjoint_left.mp (disjoint_block_disks hkj) hk hj

/-- All compact blocks are pairwise disjoint in the ACTUAL quotient, including
local/outside quotient collisions; this is not merely disjoint planar cores. -/
theorem disjoint_blocks (sign : Fin n → Bool) : Pairwise (fun k j =>
    Disjoint (range (block sign k)) (range (block sign j))) := by
  intro k j hkj
  rw [disjoint_left]
  rintro y ⟨u,rfl⟩ ⟨v,he⟩
  revert he
  refine Quot.inductionOn u ?_
  intro u
  refine Quot.inductionOn v ?_
  intro v he
  cases u with
  | inl x =>
    cases v with
    | inl y =>
      exact hkj (congrArg Sigma.fst
        ((FiniteKinkPlumbing.isClosedEmbedding_localsInclusion sign).injective he.symm))
    | inr p =>
      obtain ⟨⟨⟨l,b⟩,q⟩,ha,hp⟩ :=
        (adjunction_cell_eq_lower_iff (FiniteKinkPlumbing.localPorts sign)
          FiniteKinkPorts.outsidePort (FiniteKinkPorts.injective_outsidePort n)
          ⟨k,x⟩ (blockOutside j p)).mp he.symm
      have hlk : l = k := congrArg Sigma.fst ha
      subst l
      exact blockOutside_ne_port j k hkj.symm p (b,q) hp.symm
  | inr p =>
    cases v with
    | inl y =>
      obtain ⟨⟨⟨l,b⟩,q⟩,ha,hp⟩ :=
        (adjunction_cell_eq_lower_iff (FiniteKinkPlumbing.localPorts sign)
          FiniteKinkPorts.outsidePort (FiniteKinkPorts.injective_outsidePort n)
          ⟨j,y⟩ (blockOutside k p)).mp he
      have hlj : l = j := congrArg Sigma.fst ha
      subst l
      exact blockOutside_ne_port k j hkj p (b,q) hp.symm
    | inr q =>
      have hh := (FiniteKinkPlumbing.isClosedEmbedding_outsideInclusion sign).injective he
      have hbase : blockBase j q.1 = blockBase k p.1 :=
        congrArg (fun q : FiniteKinkPorts.Outside n => (q.1 : Plane)) hh
      have hp := blockBase_mem_disk k (mem_closedBall_zero_iff.mp p.1.property.1)
      have hq := blockBase_mem_disk j (mem_closedBall_zero_iff.mp q.1.property.1)
      rw [hbase] at hq
      exact disjoint_left.mp (disjoint_block_disks hkj) hp hq

/-- On the complete old common quotient, with each whole local patch retained,
these compact blocks recover the very map used by the actual finite tubes. -/
theorem block_common (sign : Fin n → Bool) (x : FiniteKinkGeneratorTubes.CommonSpace sign) :
    block sign (FiniteKinkGeneratorTubes.oldMap sign x).1
      (FiniteKinkGeneratorTubes.oldMap sign x).2 = FiniteKinkGeneratorTubes.actualMap sign x := by
  induction x using Quot.ind with
  | mk x =>
    cases x with
    | inl p => rcases p with ⟨k,p⟩; rfl
    | inr p =>
      rcases p with ⟨k,p⟩
      change FiniteKinkPlumbing.outsideInclusion sign
        (blockOutside k (TwoKinkGeneratorTubes.oldOutside p)) =
          FiniteKinkPlumbing.outsideInclusion sign (FiniteKinkGeneratorTubes.translatedOutside k p)
      apply congrArg (FiniteKinkPlumbing.outsideInclusion sign)
      apply Prod.ext
      · apply Subtype.ext
        exact blockBase_fixed_corridor k p.1.property
      · rfl

/-- Entire original circle × closed normal disk, not just the core circle. -/
theorem block_tube (sign : Fin n → Bool) (k : Fin n)
    (p : ExplicitFiniteGeneratorTubes.SolidTorus sign k) :
    block sign k (ExplicitProtectedTube.tube (sign k)
      (p.1, ExplicitFiniteGeneratorTubes.diskInclusion sign k p.2)) =
      ExplicitFiniteGeneratorTubes.tube sign k p := by
  have h := block_common sign (ExplicitFiniteGeneratorTubes.coordinateLift sign k p)
  rw [ExplicitFiniteGeneratorTubes.coordinateLift_spec] at h
  exact h

end Poincare4D.CassonDesignRealization.ArbitraryFinite
