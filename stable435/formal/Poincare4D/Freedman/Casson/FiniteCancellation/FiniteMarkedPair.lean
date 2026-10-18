import Poincare4D.Freedman.Casson.FiniteCancellation.FilledBlockDecomposition
import Poincare4D.Freedman.Casson.FiniteCancellation.HostNormalPhase
import Poincare4D.Freedman.Casson.FiniteCancellation.FiniteTargetGeometry
import DifferentialGeometry.Topology.Quotient.SameFibers

/-! Assembly of the actual arbitrary-finite filling. The raw outer boundary
retains its phase; a corrected marking is never treated as a raw fixed marking. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

namespace Poincare4D.CassonDesignRealization.ArbitraryFinite
open Set Metric Topology Function
open DifferentialGeometry.Topology GlobalSelfPlumbing
open CoreFramedTubeBridge ReferenceCancellation FiniteOuterTorusTwist
open scoped ContinuousMap
variable {n : ℕ}

def localPair (sign : Fin n → Bool) (k : Fin n) : LocalFilled sign k ≃ₜ CompactHandle 1 :=
  arbitraryRadiusMarkedPair (sign k) (ExplicitFiniteGeneratorTubes.radius_pos sign k)
    (ExplicitFiniteGeneratorTubes.radius_lt sign k)

/-- The single-kink map on the raw outer torus has exactly the inverse
framing twist. This is a formula on the whole normal disk, including its rim. -/
theorem localPair_outer_raw (sign : Fin n → Bool) (k : Fin n)
    (p : FiniteKinkPorts.OuterTorus 1) :
    localPair sign k (localOuterIn sign k (FiniteSingleCancellation.outerCoordinates p)) =
      (⟨p.1, sphere_subset_closedBall p.1.property⟩,
        ((FiniteCorrectedOuterMark.markingTwist (fun _ : Fin 1 => sign k)).symm p).2) := by
  let s : Fin 1 → Bool := fun _ => sign k
  let q := (FiniteCorrectedOuterMark.markingTwist s).symm p
  have h := arbitraryRadiusMarkedPair_outer (sign k)
    (ExplicitFiniteGeneratorTubes.radius_pos sign k)
    (ExplicitFiniteGeneratorTubes.radius_lt sign k) q
  have hbase : q.1 = p.1 := by
    have hb := FiniteCorrectedOuterMark.markingTwist_base s q
    rw [Homeomorph.apply_symm_apply] at hb
    exact hb.symm
  change localPair sign k (localOuterIn sign k
    (FiniteSingleCancellation.outerCoordinates (FiniteCorrectedOuterMark.markingTwist s q))) = _ at h
  rw [Homeomorph.apply_symm_apply] at h
  refine h.trans ?_
  apply Prod.ext
  · apply Subtype.ext
    exact congrArg (fun z : sphere (0 : Plane) (FiniteKinkPorts.outerRadius 1) =>
      (z : Plane)) hbase
  · rfl

theorem localPair_outer_raw_normal (sign : Fin n → Bool) (k : Fin n)
    (p : FiniteKinkPorts.OuterTorus 1) :
    ((localPair sign k (localOuterIn sign k (FiniteSingleCancellation.outerCoordinates p))).2 : Plane) =
      ((phaseCoordinate (FiniteOuterCoordinates.circleCoordinate 1 p.1)) ^
        phaseExponent (sign k) : Circle) * (p.2 : Plane) := by
  rw [localPair_outer_raw]
  change (((outerTwist 1 (FiniteCorrectedOuterMark.correction (fun _ : Fin 1 => sign k))).symm p).2 : Plane) = _
  rw [outerTwist_symm_apply, outerTwist_normal, phaseExponent_eq_neg_correction_one]

/-- Rotation by an actual continuous phase, over the same base and with the
entire original normal disk as fibre. -/
def phaseDiskHomeomorph {X : Type*} [TopologicalSpace X] (f : C(X,Circle)) :
    (X × closedBall (0 : Plane) normalRadius) ≃ₜ
      (X × closedBall (0 : Plane) normalRadius) where
  toFun p := (p.1, ⟨(f p.1 : Plane) * (p.2 : Plane), by
    apply mem_closedBall_zero_iff.mpr
    rw [norm_mul, Circle.norm_coe, one_mul]
    exact mem_closedBall_zero_iff.mp p.2.property⟩)
  invFun p := (p.1, ⟨((f p.1)⁻¹ : Circle) * (p.2 : Plane), by
    apply mem_closedBall_zero_iff.mpr
    rw [norm_mul, Circle.norm_coe, one_mul]
    exact mem_closedBall_zero_iff.mp p.2.property⟩)
  left_inv p := by
    apply Prod.ext
    · rfl
    · apply Subtype.ext
      change (((f p.1)⁻¹ : Circle) : Plane) * ((f p.1 : Plane) * (p.2 : Plane)) = p.2
      rw [← mul_assoc, ← Circle.coe_mul, inv_mul_cancel, Circle.coe_one, one_mul]
  right_inv p := by
    apply Prod.ext
    · rfl
    · apply Subtype.ext
      change (f p.1 : Plane) * ((((f p.1)⁻¹ : Circle) : Plane) * (p.2 : Plane)) = p.2
      rw [← mul_assoc, ← Circle.coe_mul, mul_inv_cancel, Circle.coe_one, one_mul]
  continuous_toFun := continuous_fst.prodMk
    (((continuous_subtype_val.comp (f.continuous.comp continuous_fst)).mul
      (continuous_subtype_val.comp continuous_snd)).subtype_mk _)
  continuous_invFun := continuous_fst.prodMk
    (((continuous_subtype_val.comp ((f.continuous.comp continuous_fst).inv)).mul
      (continuous_subtype_val.comp continuous_snd)).subtype_mk _)

def hostRotation (sign : Fin n → Bool) : hostSet n ≃ₜ hostSet n :=
  hostBaseCoordinates.trans ((phaseDiskHomeomorph (hostPhase sign)).trans hostBaseCoordinates.symm)

def blockCoordinates (sign : Fin n → Bool) (k : Fin n) : LocalFilled sign k ≃ₜ CompactHandle 1 :=
  (localPair sign k).trans (phaseDiskHomeomorph (innerPhaseExtension sign k))

def mappedHost (sign : Fin n → Bool) : C(hostSet n, CompactHandle n) :=
  hostTarget.comp ⟨hostRotation sign, (hostRotation sign).continuous⟩

def mappedBlock (sign : Fin n → Bool) (k : Fin n) : C(LocalFilled sign k, CompactHandle n) :=
  (targetBlock k).comp ⟨blockCoordinates sign k, (blockCoordinates sign k).continuous⟩

theorem injective_mappedHost (sign : Fin n → Bool) : Injective (mappedHost sign) :=
  injective_hostTarget.comp (hostRotation sign).injective

theorem injective_mappedBlock (sign : Fin n → Bool) (k : Fin n) : Injective (mappedBlock sign k) :=
  (injective_targetBlock k).comp (blockCoordinates sign k).injective

theorem mappedHost_range (sign : Fin n → Bool) : range (mappedHost sign) = range (hostTarget (n := n)) :=
  (hostRotation sign).surjective.range_comp (hostTarget (n := n))

theorem mappedBlock_range (sign : Fin n → Bool) (k : Fin n) :
    range (mappedBlock sign k) = range (targetBlock k) :=
  (blockCoordinates sign k).surjective.range_comp (targetBlock k)

theorem blockCoordinates_outer_base (sign : Fin n → Bool) (k : Fin n)
    (p : FiniteKinkPorts.OuterTorus 1) :
    ((blockCoordinates sign k (localOuterIn sign k
      (FiniteSingleCancellation.outerCoordinates p))).1 : Plane) = p.1 := by
  change ((localPair sign k (localOuterIn sign k
      (FiniteSingleCancellation.outerCoordinates p))).1 : Plane) = _
  rw [localPair_outer_raw]

/-- The physical boundary parameters of the source and target decompositions
are literally equal, including the complete normal disk. -/
theorem source_boundary_coordinates (k : Fin n) (p : FiniteKinkPorts.OuterTorus 1) :
    (targetInnerHostPoint k p).val =
      blockOutside k (outerMarkOutside (FiniteSingleCancellation.outerCoordinates p)) := by
  apply Prod.ext
  · apply Subtype.ext
    change innerBase k p.1 = FiniteKinkGeneratorTubes.blockCenter k +
      smallRadial (((FiniteSingleCancellation.outerCoordinates p).1 : Plane))
    rw [smallRadial_outer_three (mem_sphere_zero_iff_norm.mp
      (FiniteSingleCancellation.outerCoordinates p).1.property), FiniteSingleCancellation.outerCoordinates_base,
      smul_smul]
    norm_num [innerBase]
  · rfl

theorem boundary_maps_agree (sign : Fin n → Bool) (k : Fin n)
    (p : FiniteKinkPorts.OuterTorus 1) :
    mappedHost sign (targetInnerHostPoint k p) =
      mappedBlock sign k (localOuterIn sign k (FiniteSingleCancellation.outerCoordinates p)) := by
  apply Prod.ext
  · apply Subtype.ext
    change innerBase k p.1 = innerBase k
      (localPair sign k (localOuterIn sign k (FiniteSingleCancellation.outerCoordinates p))).1
    rw [localPair_outer_raw]
  · apply Subtype.ext
    change (hostPhase sign (innerHostPoint k p.1) : Plane) * (p.2 : Plane) =
      (innerPhaseExtension sign k
        (localPair sign k (localOuterIn sign k (FiniteSingleCancellation.outerCoordinates p))).1 : Plane) *
      ((localPair sign k (localOuterIn sign k (FiniteSingleCancellation.outerCoordinates p))).2 : Plane)
    rw [localPair_outer_raw_normal, hostPhase_inner, Circle.coe_mul, localPair_outer_raw]
    ring

theorem localPair_boundary_preimage (sign : Fin n → Bool) (k : Fin n) (x : LocalFilled sign k)
    (hx : ‖((localPair sign k x).1 : Plane)‖ = FiniteKinkPorts.outerRadius 1) :
    ∃ p : FiniteKinkPorts.OuterTorus 1,
      x = localOuterIn sign k (FiniteSingleCancellation.outerCoordinates p) := by
  let z : sphere (0 : Plane) (FiniteKinkPorts.outerRadius 1) :=
    ⟨(localPair sign k x).1, mem_sphere_zero_iff_norm.mpr hx⟩
  let p : FiniteKinkPorts.OuterTorus 1 :=
    FiniteCorrectedOuterMark.markingTwist (fun _ : Fin 1 => sign k) (z,(localPair sign k x).2)
  refine ⟨p, (localPair sign k).injective ?_⟩
  exact (arbitraryRadiusMarkedPair_outer (sign k)
    (ExplicitFiniteGeneratorTubes.radius_pos sign k)
    (ExplicitFiniteGeneratorTubes.radius_lt sign k) (z,(localPair sign k x).2)).symm

theorem source_mixed_iff (sign : Fin n → Bool) (k : Fin n) (p : hostSet n) (x : LocalFilled sign k) :
    parentIn sign (hostIn sign p) = filledBlock sign k x ↔
      ∃ q : FiniteKinkPorts.OuterTorus 1,
        x = localOuterIn sign k (FiniteSingleCancellation.outerCoordinates q) ∧
        p = targetInnerHostPoint k q := by
  rw [filledHost_interface]
  constructor
  · rintro ⟨a,hx,hp⟩
    let q := FiniteSingleCancellation.outerCoordinates.symm a
    have hq : FiniteSingleCancellation.outerCoordinates q = a :=
      FiniteSingleCancellation.outerCoordinates.apply_symm_apply a
    refine ⟨q, hq.symm ▸ hx, Subtype.ext ?_⟩
    rw [source_boundary_coordinates, hq]
    exact hp
  · rintro ⟨q,rfl,rfl⟩
    exact ⟨FiniteSingleCancellation.outerCoordinates q, rfl, source_boundary_coordinates k q⟩

theorem mapped_mixed_iff (sign : Fin n → Bool) (k : Fin n) (p : hostSet n) (x : LocalFilled sign k) :
    parentIn sign (hostIn sign p) = filledBlock sign k x ↔
      mappedHost sign p = mappedBlock sign k x := by
  rw [source_mixed_iff]
  constructor
  · rintro ⟨q,rfl,rfl⟩
    exact boundary_maps_agree sign k q
  · intro he
    have hn := target_overlap_norm k (hostRotation sign p) (blockCoordinates sign k x) he
    obtain ⟨q,hq⟩ := localPair_boundary_preimage sign k x hn
    refine ⟨q,hq,injective_mappedHost sign ?_⟩
    rw [he,hq]
    exact (boundary_maps_agree sign k q).symm

abbrev PieceDomain (sign : Fin n → Bool) := hostSet n ⊕ ((k : Fin n) × LocalFilled sign k)

instance compactLocalFilled (sign : Fin n → Bool) (k : Fin n) : CompactSpace (LocalFilled sign k) :=
  (localPair sign k).symm.compactSpace

def sourceProjection (sign : Fin n → Bool) : C(PieceDomain sign, Filled sign) :=
  ⟨Sum.elim ((parentIn sign).comp (hostIn sign)) (fun p => filledBlock sign p.1 p.2),
    continuous_sum_dom.mpr ⟨((parentIn sign).comp (hostIn sign)).continuous,
      continuous_sigma (fun k => (filledBlock sign k).continuous)⟩⟩

def targetProjection (sign : Fin n → Bool) : C(PieceDomain sign, CompactHandle n) :=
  ⟨Sum.elim (mappedHost sign) (fun p => mappedBlock sign p.1 p.2),
    continuous_sum_dom.mpr ⟨(mappedHost sign).continuous,
      continuous_sigma (fun k => (mappedBlock sign k).continuous)⟩⟩

theorem surjective_sourceProjection (sign : Fin n → Bool) : Surjective (sourceProjection sign) := by
  intro y
  have hy := Set.eq_univ_iff_forall.mp (filledHost_blocks_cover sign) y
  rcases hy with ⟨p,rfl⟩ | hy
  · exact ⟨Sum.inl p,rfl⟩
  · obtain ⟨k,x,rfl⟩ := mem_iUnion.mp hy
    exact ⟨Sum.inr ⟨k,x⟩,rfl⟩

theorem surjective_targetProjection (sign : Fin n → Bool) : Surjective (targetProjection sign) := by
  intro y
  have hc := target_host_blocks_cover (n := n)
  rw [← mappedHost_range sign] at hc
  have hr : (⋃ k : Fin n, range (targetBlock k)) = ⋃ k, range (mappedBlock sign k) := by
    simp only [mappedBlock_range]
  rw [hr] at hc
  have hy := Set.eq_univ_iff_forall.mp hc y
  rcases hy with ⟨p,rfl⟩ | hy
  · exact ⟨Sum.inl p,rfl⟩
  · obtain ⟨k,x,rfl⟩ := mem_iUnion.mp hy
    exact ⟨Sum.inr ⟨k,x⟩,rfl⟩

theorem projection_same_fibres (sign : Fin n → Bool) (u v : PieceDomain sign) :
    sourceProjection sign u = sourceProjection sign v ↔
      targetProjection sign u = targetProjection sign v := by
  cases u with
  | inl p =>
    cases v with
    | inl q =>
      constructor
      · intro h
        have hp := (isClosedEmbedding_parentInclusion sign (fun _ => 0)
          (fun _ => Fin.elim0)).injective h
        have he := (isClosedEmbedding_hostIn sign).injective hp
        subst q
        rfl
      · intro h
        have he := injective_mappedHost sign h
        subst q
        rfl
    | inr x => exact mapped_mixed_iff sign x.1 p x.2
  | inr x =>
    cases v with
    | inl p =>
      exact (eq_comm.trans (mapped_mixed_iff sign x.1 p x.2)).trans eq_comm
    | inr y =>
      rcases x with ⟨k,x⟩
      rcases y with ⟨j,y⟩
      by_cases hj : k = j
      · subst j
        constructor
        · intro h
          have he := injective_filledBlock sign k h
          change x = y at he
          subst y
          rfl
        · intro h
          have he := injective_mappedBlock sign k h
          change x = y at he
          subst y
          rfl
      · constructor
        · intro h
          exact (disjoint_left.mp (disjoint_filledBlocks sign hj) ⟨x,rfl⟩ ⟨y,h.symm⟩).elim
        · intro h
          have hd : Disjoint (range (mappedBlock sign k)) (range (mappedBlock sign j)) := by
            rw [mappedBlock_range, mappedBlock_range]
            exact disjoint_targetBlocks hj
          exact (disjoint_left.mp hd ⟨x,rfl⟩ ⟨y,h.symm⟩).elim

/-- A homeomorphism of the literal arbitrary finite filling, constructed by
the two actual compact quotient projections with exactly the same fibres. -/
def finitePair (sign : Fin n → Bool) : Filled sign ≃ₜ CompactHandle n :=
  homeomorphOfSameFibers (sourceProjection sign).continuous (surjective_sourceProjection sign)
    (targetProjection sign).continuous (surjective_targetProjection sign) (projection_same_fibres sign)

theorem finitePair_host (sign : Fin n → Bool) (p : hostSet n) :
    finitePair sign (parentIn sign (hostIn sign p)) = mappedHost sign p :=
  quotientHomeomorphOfSameFibers_apply _ _ (projection_same_fibres sign) (Sum.inl p)

def correctedOuterHost (sign : Fin n → Bool) (p : FiniteKinkPorts.OuterTorus n) : hostSet n :=
  hostBaseCoordinates.symm (outerHostPoint p.1,(FiniteCorrectedOuterMark.markingTwist sign p).2)

theorem outerIn_host (sign : Fin n → Bool) (p : FiniteKinkPorts.OuterTorus n) :
    outerIn sign p = parentIn sign (hostIn sign (correctedOuterHost sign p)) := by
  apply congrArg (parentIn sign)
  apply congrArg (FiniteKinkPlumbing.outsideInclusion sign)
  apply Prod.ext
  · apply Subtype.ext
    exact congrArg (fun z : sphere (0 : Plane) (FiniteKinkPorts.outerRadius n) => (z : Plane))
      (FiniteCorrectedOuterMark.markingTwist_base sign p)
  · rfl

/-- The complete corrected outer solid torus of the ORIGINAL finite filling
has identical parameters in the target, for every finite number of kinks. -/
theorem finitePair_outer (sign : Fin n → Bool) (p : FiniteKinkPorts.OuterTorus n) :
    finitePair sign (outerIn sign p) = (⟨p.1,sphere_subset_closedBall p.1.property⟩,p.2) := by
  rw [outerIn_host, finitePair_host]
  apply Prod.ext
  · rfl
  · apply Subtype.ext
    change (hostPhase sign (outerHostPoint p.1) : Plane) *
      ((FiniteCorrectedOuterMark.markingTwist sign p).2 : Plane) = p.2
    rw [hostPhase_outer, FiniteCorrectedOuterMark.markingTwist_normal,
      ← mul_assoc, ← Circle.coe_mul, ← zpow_add, neg_add_cancel, zpow_zero,
      Circle.coe_one, one_mul]

theorem exists_actual_finite_marked_pair (sign : Fin n → Bool) :
    ∃ H : Filled sign ≃ₜ CompactHandle n, ∀ p : FiniteKinkPorts.OuterTorus n,
      H (outerIn sign p) = (⟨p.1,sphere_subset_closedBall p.1.property⟩,p.2) :=
  ⟨finitePair sign, finitePair_outer sign⟩

end Poincare4D.CassonDesignRealization.ArbitraryFinite
