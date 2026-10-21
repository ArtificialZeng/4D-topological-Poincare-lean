import ActualMultiChildContract

/-!
# CL-ACTUAL-MULTICHILD-FRAMED, CP1: the actual local block interface and the radius supply

Root dispatch `7ae03052c`, CP1. These are the actual inputs of the localization, proved from the library
`LocalizedFilledBlocks`, `ParentBlockDecomposition`, `FiniteMarkedPair` and `GeneratorRadiusChange`.

* **The interface is exactly the complete local parent attaching torus** (`host_block_overlap_iff`). A host point and a
  point of the localized filled block `k` coincide iff the block point is `localOuterIn sign k (outerCoordinates q)`
  for some `q` in the WHOLE `OuterTorus 1` and the host point is `targetInnerHostPoint k q`. So the proposed torus
  interface is TRUE, with this exact parametrization. Distinct blocks are disjoint (`filledBlocks_disjoint`). Host and
  blocks cover the filling (`filledHost_blocks_cover`, library).
* **The pair on blocks** (`finitePair_block`): `finitePair sign (filledBlock sign k x) = mappedBlock sign k x =
  targetBlock k (phaseDisk (innerPhaseExtension sign k) (localPair sign k x))`.
* **The radius supply** (`radiusTransport`). This is a homeomorphism of the actual single-kink filling between ANY two
  positive radii below the protected radius. It is built from the library `filledHomeomorph` through the smaller
  radius. It fixes every outer mark `outerMark a` (`radiusTransport_outerMark`). It scales every child normal by the
  positive real ratio `r₂ / r₁`, with no twist (`radiusTransport_cell`). It preserves the whole normalized coface
  parameter (`radiusTransport_normalizedCoface`) and the literal boundary (`radiusTransport_mem_boundary_iff`,
  invariance of domain on the bidisks).
* `blockTransport sign k : RFs (sign k) ≃ₜ LocalFilled sign k` is the radius supply from the one-child radius
  `tubeRadius (fun _ => sign k)` to the block radius `ExplicitFiniteGeneratorTubes.radius sign k`. These are separate
  `Classical.choose` values, so no equality of them is assumed.
* **The actual child coface lies in its block** (`multiCoface_eq_block`): `multiCoface sign k a = finitePair sign
  (filledBlock sign k (localCoface sign k a))`, with `localCoface` the normalized coface cell at the block radius.
* **Global boundary on a block** (`block_mem_boundary_iff`): a block point is on the parent boundary iff its local pair
  normal is on the normal circle.

Not claimed: the simultaneous gluing (CP2), any `n ≥ 2` framed comparison, `FullProductExists`.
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

/-! ### The radius supply -/

section Radius

variable (negative : Bool) {r₁ r₂ : ℝ} (h₁ : 0 < r₁) (h₂ : 0 < r₂)
  (hr₁ : r₁ < ExplicitProtectedTube.radius negative) (hr₂ : r₂ < ExplicitProtectedTube.radius negative)

/-- The auxiliary support radius of the two radius changes. -/
def supportRadius (r₁ r₂ : ℝ) (R : ℝ) : ℝ := (max r₁ r₂ + R) / 2

include hr₁ in
theorem lt_supportRadius_left : r₁ < supportRadius r₁ r₂ (ExplicitProtectedTube.radius negative) := by
  unfold supportRadius; have := le_max_left r₁ r₂; linarith

include hr₂ in
theorem lt_supportRadius_right : r₂ < supportRadius r₁ r₂ (ExplicitProtectedTube.radius negative) := by
  unfold supportRadius; have := le_max_right r₁ r₂; linarith

include hr₁ hr₂ in
theorem supportRadius_lt : supportRadius r₁ r₂ (ExplicitProtectedTube.radius negative) <
    ExplicitProtectedTube.radius negative := by
  unfold supportRadius; have := max_lt hr₁ hr₂; linarith

/-- **The two-radius transport** of the actual single-kink filling, through the smaller radius. -/
def radiusTransport : GeneratorRadiusChange.Filled negative hr₁ ≃ₜ GeneratorRadiusChange.Filled negative hr₂ :=
  (GeneratorRadiusChange.filledHomeomorph negative (lt_min h₁ h₂) (min_le_left r₁ r₂)
      (lt_supportRadius_left negative hr₁ (r₂ := r₂)) (supportRadius_lt negative hr₁ hr₂)).trans
    (GeneratorRadiusChange.filledHomeomorph negative (lt_min h₁ h₂) (min_le_right r₁ r₂)
      (lt_supportRadius_right negative hr₂ (r₁ := r₁)) (supportRadius_lt negative hr₁ hr₂)).symm

/-- The transport fixes every outer mark. -/
theorem radiusTransport_outerMark (a : GlobalSelfPlumbing.OuterTorus) :
    radiusTransport negative h₁ h₂ hr₁ hr₂
        (adjunctionLower (i := GeneratorRadiusChange.handleAttach r₁) (GeneratorRadiusChange.restrictedTube negative hr₁)
          (GlobalSelfPlumbing.outerMark negative a)) =
      adjunctionLower (i := GeneratorRadiusChange.handleAttach r₂) (GeneratorRadiusChange.restrictedTube negative hr₂)
        (GlobalSelfPlumbing.outerMark negative a) := by
  unfold radiusTransport
  rw [Homeomorph.trans_apply, Homeomorph.symm_apply_eq]
  exact (GeneratorRadiusChange.filledHomeomorph_outerMark negative _ _ _ _ a).trans
    (GeneratorRadiusChange.filledHomeomorph_outerMark negative _ _ _ _ a).symm

include h₁ h₂ in
theorem norm_ratio_smul_le (w : closedBall (0 : GlobalSelfPlumbing.Plane) r₁) :
    (r₂ / r₁) • (w : GlobalSelfPlumbing.Plane) ∈ closedBall (0 : GlobalSelfPlumbing.Plane) r₂ := by
  rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (div_pos h₂ h₁).le]
  have hw := mem_closedBall_zero_iff.1 w.2
  calc r₂ / r₁ * ‖(w : GlobalSelfPlumbing.Plane)‖ ≤ r₂ / r₁ * r₁ :=
        mul_le_mul_of_nonneg_left hw (div_pos h₂ h₁).le
    _ = r₂ := div_mul_cancel₀ _ h₁.ne'

/-- The transport scales every child normal by the positive real ratio `r₂ / r₁`, with no twist. -/
theorem radiusTransport_cell (z : GeneratorRadiusChange.HandleDisk) (w : closedBall (0 : GlobalSelfPlumbing.Plane) r₁) :
    radiusTransport negative h₁ h₂ hr₁ hr₂
        (adjunctionCell (GeneratorRadiusChange.handleAttach r₁) (GeneratorRadiusChange.restrictedTube negative hr₁)
          (z, w)) =
      adjunctionCell (GeneratorRadiusChange.handleAttach r₂) (GeneratorRadiusChange.restrictedTube negative hr₂)
        (z, ⟨(r₂ / r₁) • (w : GlobalSelfPlumbing.Plane), norm_ratio_smul_le h₁ h₂ w⟩) := by
  unfold radiusTransport
  rw [Homeomorph.trans_apply, Homeomorph.symm_apply_eq, GeneratorRadiusChange.filledHomeomorph_child,
    GeneratorRadiusChange.filledHomeomorph_child]
  congr 2
  apply Subtype.ext
  change (min r₁ r₂ / r₁) • (w : GlobalSelfPlumbing.Plane) = (min r₁ r₂ / r₂) • ((r₂ / r₁) • (w : GlobalSelfPlumbing.Plane))
  rw [smul_smul]
  congr 1
  field_simp

/-- **The transport preserves the whole normalized coface parameter.** -/
theorem radiusTransport_normalizedCoface (a : Parameters) :
    radiusTransport negative h₁ h₂ hr₁ hr₂ (normalizedCoface negative h₁ hr₁ a) =
      normalizedCoface negative h₂ hr₂ a := by
  unfold normalizedCoface
  rw [radiusTransport_cell]
  congr 2
  apply Subtype.ext
  change (r₂ / r₁) • (r₁ • (a.1.toCircle : GlobalSelfPlumbing.Plane)) = r₂ • (a.1.toCircle : GlobalSelfPlumbing.Plane)
  rw [smul_smul, div_mul_cancel₀ _ h₁.ne']

/-- **The transport preserves the literal filled boundary** (invariance of domain on the bidisks). -/
theorem radiusTransport_mem_boundary_iff (x : GeneratorRadiusChange.Filled negative hr₁) :
    radiusTransport negative h₁ h₂ hr₁ hr₂ x ∈
        radiusBoundary negative h₂ hr₂ ↔ x ∈ radiusBoundary negative h₁ hr₁ := by
  let C₁ := SingleKinkCancellation.cancellation negative h₁ (hr₁.trans (ExplicitProtectedTube.radius_lt negative)).le
  let C₂ := SingleKinkCancellation.cancellation negative h₂ (hr₂.trans (ExplicitProtectedTube.radius_lt negative)).le
  let H : Bidisk 2 r₁ ≃ₜ Bidisk 2 r₂ := C₁.symm.trans ((radiusTransport negative h₁ h₂ hr₁ hr₂).trans C₂)
  have h := homeomorph_mem_bidiskBoundary_iff (by norm_num : (0 : ℝ) < 2) h₁ (by norm_num : (0 : ℝ) < 2) h₂ H (C₁ x)
  change C₂ (radiusTransport negative h₁ h₂ hr₁ hr₂ x) ∈ bidiskBoundary 2 r₂ ↔ C₁ x ∈ bidiskBoundary 2 r₁
  have he : H (C₁ x) = C₂ (radiusTransport negative h₁ h₂ hr₁ hr₂ x) := by
    change C₂ (radiusTransport negative h₁ h₂ hr₁ hr₂ (C₁.symm (C₁ x))) = _
    exact congrArg (fun z => C₂ (radiusTransport negative h₁ h₂ hr₁ hr₂ z)) (C₁.symm_apply_apply x)
  rw [he] at h
  exact h

end Radius

/-! ### The block transport: the one-child radius to the block radius -/

/-- The one-child radius of the sign of child `k`, and its protected bound. -/
theorem oneRadius_lt (sign : Fin n → Bool) (k : Fin n) :
    FiniteSingleCancellation.tubeRadius (fun _ : Fin 1 => sign k) < ExplicitProtectedTube.radius (sign k) :=
  ExplicitFiniteGeneratorTubes.radius_lt (fun _ : Fin 1 => sign k) 0

/-- **The block transport**: the actual one-child filling of the sign of child `k` (at its own original radius) to the
actual localized block `k` (at the block radius). -/
def blockTransport (sign : Fin n → Bool) (k : Fin n) : ActualBoundaryPsi.RFs (sign k) ≃ₜ LocalFilled sign k :=
  radiusTransport (sign k) (FiniteSingleCancellation.tubeRadius_pos (fun _ : Fin 1 => sign k))
    (ExplicitFiniteGeneratorTubes.radius_pos sign k) (oneRadius_lt sign k) (ExplicitFiniteGeneratorTubes.radius_lt sign k)

/-- The actual coface cell of block `k` at the block radius. -/
def localCoface (sign : Fin n → Bool) (k : Fin n) (a : Parameters) : LocalFilled sign k :=
  normalizedCoface (sign k) (ExplicitFiniteGeneratorTubes.radius_pos sign k)
    (ExplicitFiniteGeneratorTubes.radius_lt sign k) a

/-- **The one-child coface goes to the block coface**, with the whole parameter. -/
theorem blockTransport_sourceCoface (sign : Fin n → Bool) (k : Fin n) (a : Parameters) :
    blockTransport sign k (ActualBoundaryPsi.sourceCoface (sign k) a).val = localCoface sign k a := by
  rw [original_sourceCoface_eq]
  exact radiusTransport_normalizedCoface (sign k) _ _ _ _ a

/-- **The one-child parent torus goes to the block's outer torus**, with the whole corrected parameter. -/
theorem blockTransport_sourceOuter (sign : Fin n → Bool) (k : Fin n) (a : FiniteKinkPorts.OuterTorus 1) :
    blockTransport sign k (ActualBoundaryPsi.sourceOuter (sign k) a).val =
      localOuterIn sign k (FiniteSingleCancellation.outerCoordinates
        (FiniteCorrectedOuterMark.markingTwist (fun _ : Fin 1 => sign k) a)) := by
  rw [original_sourceOuter_eq]
  exact radiusTransport_outerMark (sign k) _ _ _ _ _

theorem blockTransport_mem_boundary_iff (sign : Fin n → Bool) (k : Fin n) (x : ActualBoundaryPsi.RFs (sign k)) :
    blockTransport sign k x ∈ radiusBoundary (sign k) (ExplicitFiniteGeneratorTubes.radius_pos sign k)
        (ExplicitFiniteGeneratorTubes.radius_lt sign k) ↔ x ∈ actualBoundary (sign k) :=
  radiusTransport_mem_boundary_iff (sign k) _ _ _ _ x

/-! ### The interface and the blocks -/

/-- **The host/block interface is exactly the complete local parent attaching torus.** -/
theorem host_block_overlap_iff (sign : Fin n → Bool) (k : Fin n) (p : hostSet n) (x : LocalFilled sign k) :
    parentIn sign (hostIn sign p) = filledBlock sign k x ↔
      ∃ q : FiniteKinkPorts.OuterTorus 1,
        x = localOuterIn sign k (FiniteSingleCancellation.outerCoordinates q) ∧ p = targetInnerHostPoint k q :=
  source_mixed_iff sign k p x

theorem filledBlocks_disjoint (sign : Fin n → Bool) {k j : Fin n} (hkj : k ≠ j) (x : LocalFilled sign k)
    (y : LocalFilled sign j) : filledBlock sign k x ≠ filledBlock sign j y := fun h =>
  disjoint_left.mp (disjoint_filledBlocks sign hkj) ⟨x, rfl⟩ ⟨y, h.symm⟩

/-- **The pair on a block** is the explicit block placement of the local pair. -/
theorem finitePair_block (sign : Fin n → Bool) (k : Fin n) (x : LocalFilled sign k) :
    finitePair sign (filledBlock sign k x) = mappedBlock sign k x :=
  quotientHomeomorphOfSameFibers_apply _ _ (projection_same_fibres sign) (Sum.inr ⟨k, x⟩)

theorem finitePair_block_eq (sign : Fin n → Bool) (k : Fin n) (x : LocalFilled sign k) :
    finitePair sign (filledBlock sign k x) =
      targetBlock k (phaseDiskHomeomorph (innerPhaseExtension sign k) (localPair sign k x)) :=
  finitePair_block sign k x

/-! ### The actual child coface lies in its block -/

theorem localChild_capCoordinates (sign : Fin n → Bool) (k : Fin n) (a : Parameters) :
    localChildCoordinates sign k (CassonDesignRealization.ArbitraryTree.capCoordinates 0 (cofaceParam 0 a)) =
      (⟨(1 / 2 : ℝ) • (a.2 : ℂ), ActualBoundaryPsi.coface_cell_mem_disk a⟩,
        ⟨ExplicitFiniteGeneratorTubes.radius sign k • (a.1.toCircle : ℂ), by
          rw [mem_closedBall_zero_iff, norm_smul, Circle.norm_coe, mul_one,
            Real.norm_of_nonneg (ExplicitFiniteGeneratorTubes.radius_pos sign k).le]⟩) := by
  apply Prod.ext
  · apply Subtype.ext
    change (1 / 4 : ℝ) • ((FiniteKinkPlumbing.zeroHomeomorph FiniteSingleCancellation.zeroSign
      (CassonDesignRealization.ArbitraryTree.capCoordinates 0 (cofaceParam 0 a))).1 : ℂ) = _
    rw [ActualBoundaryPsi.zeroHomeomorph_capCoordinates_fst]
    change (1 / 4 : ℝ) • ((FiniteKinkPorts.outerRadius 0 / 2) • (a.2 : ℂ)) = _
    rw [smul_smul]
    norm_num [FiniteKinkPorts.outerRadius]
  · apply Subtype.ext
    change (ExplicitFiniteGeneratorTubes.radius sign k / GlobalSelfPlumbing.normalRadius) •
      ((FiniteKinkPlumbing.zeroHomeomorph FiniteSingleCancellation.zeroSign
        (CassonDesignRealization.ArbitraryTree.capCoordinates 0 (cofaceParam 0 a))).2 : ℂ) = _
    rw [ActualBoundaryPsi.zeroHomeomorph_capCoordinates_snd]
    change (ExplicitFiniteGeneratorTubes.radius sign k / GlobalSelfPlumbing.normalRadius) •
      (GlobalSelfPlumbing.normalRadius • (a.1.toCircle : ℂ)) = _
    rw [smul_smul, div_mul_cancel₀ _ (by norm_num [GlobalSelfPlumbing.normalRadius])]

/-- **The actual child coface lies in its localized block**, at the normalized block coface. -/
theorem multiCoface_eq_block (sign : Fin n → Bool) (k : Fin n) (a : Parameters) :
    multiCoface sign k a = finitePair sign (filledBlock sign k (localCoface sign k a)) := by
  show finitePair sign (childrenInclusion sign (fun _ => 0) (fun _ => Fin.elim0)
    ⟨k, CassonDesignRealization.ArbitraryTree.capCoordinates 0 (cofaceParam 0 a)⟩) = _
  congr 1
  show _ = filledChild sign k _
  change _ = childrenInclusion sign (fun _ => 0) (fun _ => Fin.elim0) ⟨k, (localChildCoordinates sign k).symm _⟩
  congr 2
  rw [Homeomorph.eq_symm_apply, localChild_capCoordinates]

/-! ### The parent boundary on a block -/

theorem block_base_lt (k : Fin n) (y : CompactHandle 1) :
    ‖((targetBlock k y).1 : GlobalSelfPlumbing.Plane)‖ < FiniteKinkPorts.outerRadius n := by
  have hd := targetBlock_radius k y
  have hy : ‖(y.1 : GlobalSelfPlumbing.Plane)‖ ≤ 8 := by
    have := mem_closedBall_zero_iff.1 y.1.2
    norm_num [FiniteKinkPorts.outerRadius] at this
    exact this
  have hc : ‖FiniteKinkGeneratorTubes.blockCenter k‖ = 4 * (k.val : ℝ) := by
    rw [FiniteKinkGeneratorTubes.blockCenter, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg]
    exact mul_nonneg (by norm_num) (Nat.cast_nonneg k.val)
  have hk : (k.val : ℝ) + 1 ≤ n := by exact_mod_cast k.isLt
  have ht := norm_le_norm_add_norm_sub' ((targetBlock k y).1 : GlobalSelfPlumbing.Plane)
    (FiniteKinkGeneratorTubes.blockCenter k)
  rw [← dist_eq_norm, hd, hc] at ht
  norm_num [FiniteKinkPorts.outerRadius]
  nlinarith

/-- **A block point is on the parent boundary iff its local pair normal is on the normal circle.** -/
theorem block_mem_boundary_iff (sign : Fin n → Bool) (k : Fin n) (x : LocalFilled sign k) :
    finitePair sign (filledBlock sign k x) ∈ boundarySet n ↔
      ‖((localPair sign k x).2 : GlobalSelfPlumbing.Plane)‖ = GlobalSelfPlumbing.normalRadius := by
  rw [finitePair_block_eq]
  constructor
  · rintro (h | h)
    · exact absurd h (block_base_lt k _).ne
    · change ‖(((innerPhaseExtension sign k (localPair sign k x).1 : Circle) : GlobalSelfPlumbing.Plane) *
        ((localPair sign k x).2 : GlobalSelfPlumbing.Plane))‖ = _ at h
      rwa [norm_mul, Circle.norm_coe, one_mul] at h
  · intro h
    right
    change ‖(((innerPhaseExtension sign k (localPair sign k x).1 : Circle) : GlobalSelfPlumbing.Plane) *
      ((localPair sign k x).2 : GlobalSelfPlumbing.Plane))‖ = _
    rwa [norm_mul, Circle.norm_coe, one_mul]

end Poincare4D.ActualMultiChildFramed
