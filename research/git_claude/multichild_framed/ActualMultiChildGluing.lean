import ActualMultiChildInterface

/-!
# CL-ACTUAL-MULTICHILD-FRAMED, CP2: simultaneous gluing of the one-child ψ over all children

Root dispatch `7ae03052c`, CP2. The SAME one-child boundary identification ψ of CL-ACTUAL-BOUNDARY-PSI is pasted with
the identity of the parent host, simultaneously over all original children:

* the input is a one-child ψ for each child sign (`LocalPsi`), with its forced parent and coface equations. It exists
  under Codex's window product (`nonempty_localPsi`), which is kept as an explicit hypothesis;
* `blockPsi k`: ψ for the sign of child `k`, transported to the localized block `k` by the radius supply
  `blockTransport` (CP1). On the COMPLETE local parent torus it equals the local pair (`blockPsi_outer`). This uses
  the corrected marking and `localPair_outer_raw`;
* the pieces of the parent boundary are the host part (`HostB`) and the block parts (`BlockB k`, local pair normal on
  the normal circle, by CP1 `block_mem_boundary_iff`). `Epos` is their actual position, through `mappedHost` /
  `mappedBlock`. `Gval` is the new value: the identity on the host, and
  `targetBlock k ∘ phaseDisk (innerPhaseExtension sign k) ∘ blockPsi k` on block `k`;
* the seams agree (`compat`). Host and block meet exactly on the complete local torus (CP1 `host_block_overlap_iff`),
  where `blockPsi` is the local pair. Blocks are disjoint. The values separate (`sep`) by `target_interface_iff` and
  `disjoint_targetBlocks`. Every boundary point is a value (`surjective_Gval`);
* **`multiChildFramed_of_localPsi`**: the receipt-99 quotient gluing gives ONE homeomorphism `H` of `BoundarySphere n`.
  It fixes the whole parent torus `OuterTorus n` pointwise and sends every child coface onto its actual target, for
  all children simultaneously, with gauge `rL = true`, `rN = sign`;
* **`multiChildFramed_of_product`** and **`correctedMultiChild_of_product`**: the same, conditional on
  `FullProductExists` at the child signs. At `n = 1` this agrees with CP3 via CP0's `multiChild_one_iff`.

Not claimed: `FullProductExists` (Codex, OPEN), hence no unconditional multi-child statement. Also not claimed: depth
coherence, the τ-labelled six-stage control, radial coherence, Thm 5.1 control, Casson standardness, DET, Poincaré.
-/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096

namespace Poincare4D.ActualMultiChildFramed

open Set Metric Topology
open DifferentialGeometry.Topology
open Poincare4D.ActualSignedRamifiedDesignBridge
open Poincare4D.ActualFilledCutBallBoundary
open Poincare4D.ActualCofaceSmallRadiusTransport
open Poincare4D.CassonDesignRealization.ArbitraryFinite
open Poincare4D.CoreFramedTubeBridge

variable {n : ℕ}

/-! ### The local boundary -/

/-- The local filled boundary of block `k`, at the block radius. -/
abbrev LocalBoundary (sign : Fin n → Bool) (k : Fin n) : Set (LocalFilled sign k) :=
  radiusBoundary (sign k) (ExplicitFiniteGeneratorTubes.radius_pos sign k) (ExplicitFiniteGeneratorTubes.radius_lt sign k)

/-- **The local pair preserves the boundary** (invariance of domain on the bidisks). -/
theorem localPair_mem_boundary_iff (sign : Fin n → Bool) (k : Fin n) (y : LocalFilled sign k) :
    localPair sign k y ∈ boundarySet 1 ↔ y ∈ LocalBoundary sign k := by
  let C := SingleKinkCancellation.cancellation (sign k) (ExplicitFiniteGeneratorTubes.radius_pos sign k)
    (((ExplicitFiniteGeneratorTubes.radius_lt sign k).trans (ExplicitProtectedTube.radius_lt (sign k))).le)
  let h : Bidisk (FiniteKinkPorts.outerRadius 1) GlobalSelfPlumbing.normalRadius ≃ₜ
      Bidisk 2 (ExplicitFiniteGeneratorTubes.radius sign k) := (localPair sign k).symm.trans C
  have hy := homeomorph_mem_bidiskBoundary_iff (FiniteKinkPorts.outerRadius_pos 1)
    (by norm_num [GlobalSelfPlumbing.normalRadius]) (by norm_num) (ExplicitFiniteGeneratorTubes.radius_pos sign k)
    h (localPair sign k y)
  have he : h (localPair sign k y) = C y := by
    change C ((localPair sign k).symm (localPair sign k y)) = _
    exact congrArg C ((localPair sign k).symm_apply_apply y)
  rw [he] at hy
  exact hy.symm

/-! ### The one-child ψ, as data -/

/-- **A one-child boundary identification** of the sign `s`, with its forced parent and coface equations: the output
of `exists_actual_boundary_psi_gauge`. -/
structure LocalPsi (s : Bool) where
  ψ : actualBoundary s ≃ₜ BoundarySphere 1
  outer : ∀ a : FiniteKinkPorts.OuterTorus 1, ψ (ActualBoundaryPsi.sourceOuter s a) = parentOuter a
  coface : ∀ a : Parameters,
    (ψ (ActualBoundaryPsi.sourceCoface s a) : CompactHandle 1) = ActualBoundaryPsi.target s true s a

/-- The one-child ψ exists under Codex's window product at that sign. -/
theorem nonempty_localPsi (s : Bool) (hΦ : ActualBoundaryPsi.TargetWindowProduct.FullProductExists s) : Nonempty (LocalPsi s) := by
  obtain ⟨ψ, h1, h2⟩ := ActualBoundaryPsi.exists_actual_boundary_psi_gauge s hΦ
  exact ⟨⟨ψ, h1, h2⟩⟩

section Glue

variable (sign : Fin n → Bool) (P : ∀ k, LocalPsi (sign k))

/-- The block transport, restricted to the boundaries. -/
def blockBoundaryTransport (k : Fin n) : actualBoundary (sign k) ≃ₜ LocalBoundary sign k :=
  (blockTransport sign k).subtype (fun x => (blockTransport_mem_boundary_iff sign k x).symm)

/-- **The transported one-child ψ of block `k`.** -/
def blockPsi (k : Fin n) : LocalBoundary sign k ≃ₜ BoundarySphere 1 :=
  (blockBoundaryTransport sign k).symm.trans (P k).ψ

theorem localOuter_mem (k : Fin n) (q : FiniteKinkPorts.OuterTorus 1) :
    localOuterIn sign k (FiniteSingleCancellation.outerCoordinates q) ∈ LocalBoundary sign k := by
  have h := blockTransport_sourceOuter sign k ((FiniteCorrectedOuterMark.markingTwist (fun _ : Fin 1 => sign k)).symm q)
  rw [Homeomorph.apply_symm_apply] at h
  rw [← h]
  exact (blockTransport_mem_boundary_iff sign k _).2 (ActualBoundaryPsi.sourceOuter (sign k) _).2

theorem blockBoundaryTransport_sourceOuter (k : Fin n) (a : FiniteKinkPorts.OuterTorus 1) :
    (blockBoundaryTransport sign k (ActualBoundaryPsi.sourceOuter (sign k) a) : LocalFilled sign k) =
      localOuterIn sign k (FiniteSingleCancellation.outerCoordinates
        (FiniteCorrectedOuterMark.markingTwist (fun _ : Fin 1 => sign k) a)) :=
  blockTransport_sourceOuter sign k a

/-- **On the complete local parent torus, the transported ψ is the local pair.** -/
theorem blockPsi_outer (k : Fin n) (q : FiniteKinkPorts.OuterTorus 1) :
    (blockPsi sign P k ⟨_, localOuter_mem sign k q⟩ : CompactHandle 1) =
      localPair sign k (localOuterIn sign k (FiniteSingleCancellation.outerCoordinates q)) := by
  set a := (FiniteCorrectedOuterMark.markingTwist (fun _ : Fin 1 => sign k)).symm q with ha
  have hq : FiniteCorrectedOuterMark.markingTwist (fun _ : Fin 1 => sign k) a = q := by
    rw [ha, Homeomorph.apply_symm_apply]
  have hpt : (⟨_, localOuter_mem sign k q⟩ : LocalBoundary sign k) =
      blockBoundaryTransport sign k (ActualBoundaryPsi.sourceOuter (sign k) a) := by
    apply Subtype.ext
    rw [blockBoundaryTransport_sourceOuter, hq]
  rw [hpt]
  show ((P k).ψ ((blockBoundaryTransport sign k).symm
    (blockBoundaryTransport sign k (ActualBoundaryPsi.sourceOuter (sign k) a))) : CompactHandle 1) = _
  rw [Homeomorph.symm_apply_apply, (P k).outer, localPair_outer_raw]
  have hb := FiniteCorrectedOuterMark.markingTwist_base (fun _ : Fin 1 => sign k) a
  rw [hq] at hb
  exact Prod.ext (Subtype.ext (congrArg (fun z : sphere (0 : GlobalSelfPlumbing.Plane) _ => (z : GlobalSelfPlumbing.Plane))
    hb.symm)) rfl

/-- A local boundary point whose transported ψ is on the parent sphere lies on the local parent torus. -/
theorem blockPsi_onTorus (k : Fin n) (y : LocalBoundary sign k)
    (hy : ‖((blockPsi sign P k y).val.1 : GlobalSelfPlumbing.Plane)‖ = FiniteKinkPorts.outerRadius 1) :
    ∃ q, (y : LocalFilled sign k) = localOuterIn sign k (FiniteSingleCancellation.outerCoordinates q) := by
  set w := blockPsi sign P k y with hw
  let a : FiniteKinkPorts.OuterTorus 1 := (⟨(w.val.1 : GlobalSelfPlumbing.Plane), mem_sphere_zero_iff_norm.2 hy⟩, w.val.2)
  have hwa : w = parentOuter a := Subtype.ext (Prod.ext (Subtype.ext rfl) rfl)
  have hy' : y = blockBoundaryTransport sign k (ActualBoundaryPsi.sourceOuter (sign k) a) := by
    apply (blockPsi sign P k).injective
    show blockPsi sign P k y = (P k).ψ ((blockBoundaryTransport sign k).symm
      (blockBoundaryTransport sign k (ActualBoundaryPsi.sourceOuter (sign k) a)))
    rw [Homeomorph.symm_apply_apply, (P k).outer, ← hwa]
  refine ⟨FiniteCorrectedOuterMark.markingTwist (fun _ : Fin 1 => sign k) a, ?_⟩
  rw [hy']
  exact blockBoundaryTransport_sourceOuter sign k a

/-- Off the local parent torus, a local boundary point has its local pair normal on the normal circle. -/
theorem localPair_normal_of_not_torus (k : Fin n) (y : LocalBoundary sign k)
    (ht : ¬ ∃ q, (y : LocalFilled sign k) = localOuterIn sign k (FiniteSingleCancellation.outerCoordinates q)) :
    ‖((localPair sign k y.val).2 : GlobalSelfPlumbing.Plane)‖ = GlobalSelfPlumbing.normalRadius := by
  rcases (localPair_mem_boundary_iff sign k y.val).2 y.2 with h8 | hn
  · exact absurd (localPair_boundary_preimage sign k y.val h8) ht
  · exact hn

/-- **The normal law of the transported ψ** on the block part. -/
theorem blockPsi_normal (k : Fin n) (y : LocalBoundary sign k)
    (hy : ‖((localPair sign k y.val).2 : GlobalSelfPlumbing.Plane)‖ = GlobalSelfPlumbing.normalRadius) :
    ‖((blockPsi sign P k y).val.2 : GlobalSelfPlumbing.Plane)‖ = GlobalSelfPlumbing.normalRadius := by
  by_cases ht : ∃ q, (y : LocalFilled sign k) = localOuterIn sign k (FiniteSingleCancellation.outerCoordinates q)
  · obtain ⟨q, hq⟩ := ht
    have hy' : y = ⟨_, localOuter_mem sign k q⟩ := Subtype.ext hq
    rw [hy', blockPsi_outer]
    rw [hq] at hy
    exact hy
  · rcases (blockPsi sign P k y).2 with h8 | hn
    · exact absurd (blockPsi_onTorus sign P k y h8) ht
    · exact hn

theorem blockPsi_coface (k : Fin n) (a : Parameters) (h : localCoface sign k a ∈ LocalBoundary sign k) :
    (blockPsi sign P k ⟨localCoface sign k a, h⟩ : CompactHandle 1) =
      ActualBoundaryPsi.target (sign k) true (sign k) a := by
  have hpt : (⟨localCoface sign k a, h⟩ : LocalBoundary sign k) =
      blockBoundaryTransport sign k (ActualBoundaryPsi.sourceCoface (sign k) a) :=
    Subtype.ext (blockTransport_sourceCoface sign k a).symm
  rw [hpt]
  show ((P k).ψ ((blockBoundaryTransport sign k).symm
    (blockBoundaryTransport sign k (ActualBoundaryPsi.sourceCoface (sign k) a))) : CompactHandle 1) = _
  rw [Homeomorph.symm_apply_apply]
  exact (P k).coface a

/-! ### The pieces of the parent boundary -/

/-- The host part. -/
def HostB : Set (hostSet n) := {p | mappedHost sign p ∈ boundarySet n}

/-- The block parts: local pair normal on the normal circle. -/
def BlockB (k : Fin n) : Set (LocalFilled sign k) :=
  {y | ‖((localPair sign k y).2 : GlobalSelfPlumbing.Plane)‖ = GlobalSelfPlumbing.normalRadius}

theorem BlockB_local (k : Fin n) {y : LocalFilled sign k} (hy : y ∈ BlockB sign k) : y ∈ LocalBoundary sign k :=
  (localPair_mem_boundary_iff sign k y).1 (Or.inr hy)

instance compactLocalFilled (k : Fin n) : CompactSpace (LocalFilled sign k) := (localPair sign k).symm.compactSpace

theorem isClosed_HostB : IsClosed (HostB sign) := (isClosed_boundarySet n).preimage (mappedHost sign).continuous

theorem isClosed_BlockB (k : Fin n) : IsClosed (BlockB sign k) :=
  isClosed_eq (continuous_norm.comp (continuous_subtype_val.comp (continuous_snd.comp (localPair sign k).continuous)))
    continuous_const

instance compactHostB : CompactSpace (HostB sign) := isCompact_iff_compactSpace.mp (isClosed_HostB sign).isCompact

instance compactBlockB (k : Fin n) : CompactSpace (BlockB sign k) :=
  isCompact_iff_compactSpace.mp (isClosed_BlockB sign k).isCompact

/-- The pieces. -/
abbrev Pieces := HostB sign ⊕ (Σ k : Fin n, BlockB sign k)

theorem mappedBlock_mem (k : Fin n) (y : BlockB sign k) : mappedBlock sign k y.1 ∈ boundarySet n := by
  rw [← finitePair_block]
  exact (block_mem_boundary_iff sign k y.1).2 y.2

/-- **The actual position** of a piece point on the parent boundary. -/
def Epos : Pieces sign → BoundarySphere n :=
  Sum.elim (fun p => ⟨mappedHost sign p.1, p.2⟩) (fun x => ⟨mappedBlock sign x.1 x.2.1, mappedBlock_mem sign x.1 x.2⟩)

theorem phase_norm (k : Fin n) (w : CompactHandle 1) :
    ‖((phaseDiskHomeomorph (innerPhaseExtension sign k) w).2 : GlobalSelfPlumbing.Plane)‖ = ‖(w.2 : GlobalSelfPlumbing.Plane)‖ := by
  change ‖(((innerPhaseExtension sign k w.1 : Circle) : GlobalSelfPlumbing.Plane) * (w.2 : GlobalSelfPlumbing.Plane))‖ = _
  rw [norm_mul, Circle.norm_coe, one_mul]

theorem Gval_block_mem (k : Fin n) (y : BlockB sign k) :
    targetBlock k (phaseDiskHomeomorph (innerPhaseExtension sign k)
      (blockPsi sign P k ⟨y.1, BlockB_local sign k y.2⟩).val) ∈ boundarySet n := by
  right
  change ‖((phaseDiskHomeomorph (innerPhaseExtension sign k)
    (blockPsi sign P k ⟨y.1, BlockB_local sign k y.2⟩).val).2 : GlobalSelfPlumbing.Plane)‖ = _
  rw [phase_norm]
  exact blockPsi_normal sign P k _ y.2

/-- **The new value**: the identity on the host, the transported one-child ψ on each block. -/
def Gval : Pieces sign → BoundarySphere n :=
  Sum.elim (fun p => ⟨mappedHost sign p.1, p.2⟩)
    (fun x => ⟨targetBlock x.1 (phaseDiskHomeomorph (innerPhaseExtension sign x.1)
      (blockPsi sign P x.1 ⟨x.2.1, BlockB_local sign x.1 x.2.2⟩).val), Gval_block_mem sign P x.1 x.2⟩)

theorem continuous_Epos : Continuous (Epos sign) := by
  refine continuous_sumElim.2 ⟨?_, ?_⟩
  · exact ((mappedHost sign).continuous.comp continuous_subtype_val).subtype_mk _
  · refine Continuous.subtype_mk (continuous_sigma fun k => ?_) _
    exact (mappedBlock sign k).continuous.comp continuous_subtype_val

theorem continuous_Gval : Continuous (Gval sign P) := by
  refine continuous_sumElim.2 ⟨?_, ?_⟩
  · exact ((mappedHost sign).continuous.comp continuous_subtype_val).subtype_mk _
  · refine Continuous.subtype_mk (continuous_sigma fun k => ?_) _
    have h1 : Continuous (fun y : BlockB sign k => (⟨y.1, BlockB_local sign k y.2⟩ : LocalBoundary sign k)) :=
      continuous_subtype_val.subtype_mk _
    exact (targetBlock k).continuous.comp ((phaseDiskHomeomorph (innerPhaseExtension sign k)).continuous.comp
      (continuous_subtype_val.comp ((blockPsi sign P k).continuous.comp h1)))

/-! ### Surjectivity, seams and separation -/

theorem surjective_Epos : Function.Surjective (Epos sign) := by
  intro y
  have hc := (Set.eq_univ_iff_forall.mp (filledHost_blocks_cover sign)) ((finitePair sign).symm y.val)
  rcases hc with ⟨p, hp⟩ | hb
  · have hv : mappedHost sign p = y.val := by
      rw [← finitePair_host]
      exact (congrArg (finitePair sign) hp).trans ((finitePair sign).apply_symm_apply y.val)
    exact ⟨Sum.inl ⟨p, show mappedHost sign p ∈ boundarySet n from hv ▸ y.2⟩, Subtype.ext hv⟩
  · obtain ⟨k, hk⟩ := mem_iUnion.mp hb
    obtain ⟨z, hz⟩ := hk
    have hv : finitePair sign (filledBlock sign k z) = y.val := by
      rw [hz, Homeomorph.apply_symm_apply]
    have hzB : z ∈ BlockB sign k := (block_mem_boundary_iff sign k z).1 (hv ▸ y.2)
    refine ⟨Sum.inr ⟨k, ⟨z, hzB⟩⟩, Subtype.ext ?_⟩
    show mappedBlock sign k z = y.val
    rw [← finitePair_block]
    exact hv

theorem block_value_eq_of_torus (k : Fin n) (y : BlockB sign k) (q : FiniteKinkPorts.OuterTorus 1)
    (hq : y.1 = localOuterIn sign k (FiniteSingleCancellation.outerCoordinates q)) :
    Gval sign P (Sum.inr ⟨k, y⟩) = Epos sign (Sum.inr ⟨k, y⟩) := by
  apply Subtype.ext
  show targetBlock k (phaseDiskHomeomorph (innerPhaseExtension sign k)
    (blockPsi sign P k ⟨y.1, BlockB_local sign k y.2⟩).val) = mappedBlock sign k y.1
  have hy' : (⟨y.1, BlockB_local sign k y.2⟩ : LocalBoundary sign k) = ⟨_, localOuter_mem sign k q⟩ := Subtype.ext hq
  rw [hy', blockPsi_outer, ← hq]
  rfl

/-- **All seams agree.** -/
theorem compat : ∀ p p' : Pieces sign, Epos sign p = Epos sign p' → Gval sign P p = Gval sign P p' := by
  have hmix : ∀ (p : HostB sign) (x : Σ k : Fin n, BlockB sign k),
      Epos sign (Sum.inl p) = Epos sign (Sum.inr x) → Gval sign P (Sum.inl p) = Gval sign P (Sum.inr x) := by
    rintro p ⟨k, y⟩ h
    have h' : mappedHost sign p.1 = mappedBlock sign k y.1 := congrArg Subtype.val h
    obtain ⟨q, hq, _⟩ := (source_mixed_iff sign k p.1 y.1).1 ((mapped_mixed_iff sign k p.1 y.1).2 h')
    rw [block_value_eq_of_torus sign P k y q hq]
    exact h
  rintro (p | ⟨k, y⟩) (p' | ⟨j, y'⟩) h
  · exact h
  · exact hmix p ⟨j, y'⟩ h
  · exact (hmix p' ⟨k, y⟩ h.symm).symm
  · have h' : mappedBlock sign k y.1 = mappedBlock sign j y'.1 := congrArg Subtype.val h
    by_cases hkj : k = j
    · subst hkj
      have he : y = y' := Subtype.ext (injective_mappedBlock sign k h')
      rw [he]
    · exfalso
      have h1 : mappedBlock sign k y.1 ∈ range (targetBlock k) := (mappedBlock_range sign k) ▸ ⟨y.1, rfl⟩
      have h2 : mappedBlock sign j y'.1 ∈ range (targetBlock j) := (mappedBlock_range sign j) ▸ ⟨y'.1, rfl⟩
      rw [h'] at h1
      exact disjoint_left.mp (disjoint_targetBlocks hkj) h1 h2

/-- **The values separate.** -/
theorem sep : ∀ p p' : Pieces sign, Gval sign P p = Gval sign P p' → Epos sign p = Epos sign p' := by
  have hmix : ∀ (p : HostB sign) (x : Σ k : Fin n, BlockB sign k),
      Gval sign P (Sum.inl p) = Gval sign P (Sum.inr x) → Epos sign (Sum.inl p) = Epos sign (Sum.inr x) := by
    rintro p ⟨k, y⟩ h
    have h' : hostTarget (hostRotation sign p.1) = targetBlock k (phaseDiskHomeomorph (innerPhaseExtension sign k)
        (blockPsi sign P k ⟨y.1, BlockB_local sign k y.2⟩).val) := congrArg Subtype.val h
    obtain ⟨z, hz, _⟩ := (target_interface_iff k _ _).1 h'
    have h8 : ‖((blockPsi sign P k ⟨y.1, BlockB_local sign k y.2⟩).val.1 : GlobalSelfPlumbing.Plane)‖ =
        FiniteKinkPorts.outerRadius 1 := by
      have := congrArg norm hz
      change ‖((blockPsi sign P k ⟨y.1, BlockB_local sign k y.2⟩).val.1 : GlobalSelfPlumbing.Plane)‖ = _ at this
      rw [this, mem_sphere_zero_iff_norm.1 z.2]
    obtain ⟨q, hq⟩ := blockPsi_onTorus sign P k _ h8
    rw [← block_value_eq_of_torus sign P k y q hq]
    exact h
  rintro (p | ⟨k, y⟩) (p' | ⟨j, y'⟩) h
  · exact h
  · exact hmix p ⟨j, y'⟩ h
  · exact (hmix p' ⟨k, y⟩ h.symm).symm
  · have h' := congrArg Subtype.val h
    change targetBlock k (phaseDiskHomeomorph (innerPhaseExtension sign k)
        (blockPsi sign P k ⟨y.1, BlockB_local sign k y.2⟩).val) =
      targetBlock j (phaseDiskHomeomorph (innerPhaseExtension sign j)
        (blockPsi sign P j ⟨y'.1, BlockB_local sign j y'.2⟩).val) at h'
    by_cases hkj : k = j
    · subst hkj
      have h1 := injective_targetBlock k h'
      have h2 := (phaseDiskHomeomorph (innerPhaseExtension sign k)).injective h1
      have h3 := (blockPsi sign P k).injective (Subtype.ext h2)
      have h4 : (y : LocalFilled sign k) = y' := congrArg (fun z : LocalBoundary sign k => z.val) h3
      have he : y = y' := Subtype.ext h4
      rw [he]
    · exfalso
      have h1 : targetBlock k (phaseDiskHomeomorph (innerPhaseExtension sign k)
          (blockPsi sign P k ⟨y.1, BlockB_local sign k y.2⟩).val) ∈ range (targetBlock k) := ⟨_, rfl⟩
      have h2 : targetBlock k (phaseDiskHomeomorph (innerPhaseExtension sign k)
          (blockPsi sign P k ⟨y.1, BlockB_local sign k y.2⟩).val) ∈ range (targetBlock j) := by
        rw [h']
        exact ⟨_, rfl⟩
      exact disjoint_left.mp (disjoint_targetBlocks hkj) h1 h2

/-- **Every parent boundary point is a value.** -/
theorem surjective_Gval : Function.Surjective (Gval sign P) := by
  intro y
  have hc := (Set.eq_univ_iff_forall.mp (target_host_blocks_cover (n := n))) y.val
  rcases hc with ⟨p'', hp⟩ | hb
  · set p := (hostRotation sign).symm p'' with hpdef
    have hv : mappedHost sign p = y.val := by
      show hostTarget (hostRotation sign ((hostRotation sign).symm p'')) = y.val
      rw [Homeomorph.apply_symm_apply]
      exact hp
    exact ⟨Sum.inl ⟨p, show mappedHost sign p ∈ boundarySet n from hv ▸ y.2⟩, Subtype.ext hv⟩
  · obtain ⟨k, hk⟩ := mem_iUnion.mp hb
    obtain ⟨w, hw⟩ := hk
    set w' := (phaseDiskHomeomorph (innerPhaseExtension sign k)).symm w with hw'
    have hn : ‖(w.2 : GlobalSelfPlumbing.Plane)‖ = GlobalSelfPlumbing.normalRadius := by
      rcases (hw ▸ y.2 : targetBlock k w ∈ boundarySet n) with h8 | h
      · exact absurd h8 (block_base_lt k w).ne
      · exact h
    have hn' : ‖(w'.2 : GlobalSelfPlumbing.Plane)‖ = GlobalSelfPlumbing.normalRadius := by
      have := phase_norm sign k w'
      rw [hw', Homeomorph.apply_symm_apply] at this
      rw [← this]; exact hn
    let w'' : BoundarySphere 1 := ⟨w', Or.inr hn'⟩
    set z := (blockPsi sign P k).symm w'' with hz
    have hzB : (z : LocalFilled sign k) ∈ BlockB sign k := by
      by_cases ht : ∃ q, (z : LocalFilled sign k) = localOuterIn sign k (FiniteSingleCancellation.outerCoordinates q)
      · obtain ⟨q, hq⟩ := ht
        have hz' : z = ⟨_, localOuter_mem sign k q⟩ := Subtype.ext hq
        have he := blockPsi_outer sign P k q
        rw [← hz', hz, Homeomorph.apply_symm_apply] at he
        show ‖((localPair sign k z.val).2 : GlobalSelfPlumbing.Plane)‖ = _
        rw [hq, ← he]
        exact hn'
      · exact localPair_normal_of_not_torus sign k z ht
    refine ⟨Sum.inr ⟨k, ⟨z.val, hzB⟩⟩, Subtype.ext ?_⟩
    show targetBlock k (phaseDiskHomeomorph (innerPhaseExtension sign k)
      (blockPsi sign P k ⟨z.val, BlockB_local sign k hzB⟩).val) = y.val
    have hzz : (⟨z.val, BlockB_local sign k hzB⟩ : LocalBoundary sign k) = z := rfl
    rw [hzz, hz, Homeomorph.apply_symm_apply]
    show targetBlock k (phaseDiskHomeomorph (innerPhaseExtension sign k) w') = y.val
    rw [hw', Homeomorph.apply_symm_apply]
    exact hw

/-! ### The simultaneous homeomorphism -/

theorem localCoface_mem_BlockB (k : Fin n) (a : Parameters) : localCoface sign k a ∈ BlockB sign k := by
  have hL : localCoface sign k a ∈ LocalBoundary sign k := by
    rw [← blockTransport_sourceCoface]
    exact (blockTransport_mem_boundary_iff sign k _).2 (ActualBoundaryPsi.sourceCoface (sign k) a).2
  by_cases ht : ∃ q, localCoface sign k a = localOuterIn sign k (FiniteSingleCancellation.outerCoordinates q)
  · exfalso
    obtain ⟨q, hq⟩ := ht
    have h1 : blockTransport sign k (ActualBoundaryPsi.sourceCoface (sign k) a).val =
        blockTransport sign k (ActualBoundaryPsi.sourceOuter (sign k)
          ((FiniteCorrectedOuterMark.markingTwist (fun _ : Fin 1 => sign k)).symm q)).val := by
      rw [blockTransport_sourceCoface, blockTransport_sourceOuter, Homeomorph.apply_symm_apply]
      exact hq
    exact ActualBoundaryPsi.sourceOuter_ne_sourceCoface (sign k) _ a
      (Subtype.ext ((blockTransport sign k).injective h1).symm)
  · exact localPair_normal_of_not_torus sign k ⟨_, hL⟩ ht

/-- Every original child coface lies on the parent boundary. -/
theorem multiCoface_mem_boundary (k : Fin n) (a : Parameters) : multiCoface sign k a ∈ boundarySet n := by
  rw [multiCoface_eq_block, finitePair_block]
  exact mappedBlock_mem sign k ⟨_, localCoface_mem_BlockB sign k a⟩

include P in
/-- **The simultaneous multi-child framed comparison**, from one-child ψ data at the child signs. -/
theorem multiChildFramed_of_localPsi : MultiChildFramedStatement sign (fun _ => true) sign := by
  obtain ⟨χ, hχc, hχ⟩ := ActualBoundaryPsi.exists_glue (continuous_Epos sign) (continuous_Gval sign P)
    (surjective_Epos sign) (compat sign P)
  have hinj := ActualBoundaryPsi.glue_injective (surjective_Epos sign) (sep sign P) hχ
  have hsurj : Function.Surjective χ := fun y => by
    obtain ⟨p, hp⟩ := surjective_Gval sign P y
    exact ⟨Epos sign p, (hχ p).trans hp⟩
  have : CompactSpace (BoundarySphere n) :=
    Function.Surjective.compactSpace (continuous_Epos sign) (surjective_Epos sign)
  let H : BoundarySphere n ≃ₜ BoundarySphere n :=
    hχc.homeoOfEquivCompactToT2 (f := Equiv.ofBijective χ ⟨hinj, hsurj⟩)
  have hH : ∀ p, H (Epos sign p) = Gval sign P p := hχ
  refine ⟨H, fun p => ?_, fun k a => ?_⟩
  · have hmem : correctedOuterHost sign p ∈ HostB sign := by
      show mappedHost sign (correctedOuterHost sign p) ∈ boundarySet n
      rw [← finitePair_host, ← outerIn_host, finitePair_outer]
      exact (parentOuterN p).2
    have he : Epos sign (Sum.inl ⟨correctedOuterHost sign p, hmem⟩) = parentOuterN p := by
      apply Subtype.ext
      show mappedHost sign (correctedOuterHost sign p) = _
      rw [← finitePair_host, ← outerIn_host, finitePair_outer]
      rfl
    rw [← he, hH]
    rfl
  · have hz := localCoface_mem_BlockB sign k a
    have he : (Epos sign (Sum.inr ⟨k, ⟨localCoface sign k a, hz⟩⟩)).val = multiCoface sign k a := by
      show mappedBlock sign k (localCoface sign k a) = _
      rw [multiCoface_eq_block, finitePair_block]
    have ha : multiCoface sign k a ∈ boundarySet n := he ▸ (Epos sign (Sum.inr ⟨k, ⟨localCoface sign k a, hz⟩⟩)).2
    refine ⟨ha, ?_⟩
    have hpt : (⟨multiCoface sign k a, ha⟩ : BoundarySphere n) = Epos sign (Sum.inr ⟨k, ⟨localCoface sign k a, hz⟩⟩) :=
      Subtype.ext he.symm
    rw [hpt, hH]
    show targetBlock k (phaseDiskHomeomorph (innerPhaseExtension sign k)
      (blockPsi sign P k ⟨localCoface sign k a, BlockB_local sign k hz⟩).val) = _
    rw [blockPsi_coface sign P k a]
    rfl

end Glue

/-- **The SAME one-child ψ at every child**: one ψ per sign, pasted at every child of that sign. -/
theorem multiChildFramed_of_psi (sign : Fin n → Bool) (Q : ∀ s : Bool, LocalPsi s) :
    MultiChildFramedStatement sign (fun _ => true) sign :=
  multiChildFramed_of_localPsi sign (fun k => Q (sign k))

/-- **Consistency at one child**: the simultaneous gluing at `n = 1` gives back the one-child framed face statement of
CL-ACTUAL-BOUNDARY-PSI, through CP0's exact reduction `multiChild_one_iff`. -/
theorem framedFace_of_multiChild_one (s : Bool) (Q : LocalPsi s) :
    FramedFaceStatement (actualCoface s) (ActualBoundaryPsi.target s true s) :=
  (multiChild_one_iff s true s).1 (multiChildFramed_of_localPsi (fun _ : Fin 1 => s) (fun _ => Q))

/-- **The simultaneous multi-child framed comparison**, conditional on Codex's window product at the child signs. -/
theorem multiChildFramed_of_product (sign : Fin n → Bool)
    (hΦ : ∀ k, ActualBoundaryPsi.TargetWindowProduct.FullProductExists (sign k)) :
    MultiChildFramedStatement sign (fun _ => true) sign :=
  multiChildFramed_of_localPsi sign (fun k => (nonempty_localPsi (sign k) (hΦ k)).some)

/-- **The multi-child checkpoint**, conditional on Codex's window product at both signs. -/
theorem correctedMultiChild_of_product (hΦ : ∀ s : Bool, ActualBoundaryPsi.TargetWindowProduct.FullProductExists s) :
    CorrectedMultiChildCheckpoint :=
  fun _ sign => ⟨fun _ => true, sign, multiChildFramed_of_product sign (fun k => hΦ (sign k))⟩

end Poincare4D.ActualMultiChildFramed
