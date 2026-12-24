import Submission.P4D.Port436
import Submission.P4D.UnboundedFactorSurjective
import Submission.P4D.OpenProductHomeomorph
import Submission.P4D.AllFactorParametrizations
import Submission.P4D.DifferentialGeometry.Topology.InvarianceOfDomainManifold

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


open Set Metric Classical Topology
open DifferentialGeometry.Topology
open DifferentialGeometry.Topology.PiecewiseLinear

namespace EdwardsKirbyExpandedDerivedChart
open EdwardsKirbyDerivedHandlePair

abbrev CoordinateProduct (k : ℕ) := (Fin k → ℝ) × (Fin (4 - k) → ℝ)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces] {s : Finset E} (hs : s ∈ K.faces)
  {k : ℕ}
  (f : SupDisk k ≃ₜ (lowerFactor K hs).space)
  (g : SupDisk (4 - k) ≃ₜ (upperFactor K hs).space)
  (hf : ∀ p, (f p : E) ∈ (upperLink (lowerCone K hs) {s.centroid ℝ id}).space ↔ ‖p.val‖ = 1)
  (hg : ∀ p, (g p : E) ∈ (upperLink (upperCone K hs) {s.centroid ℝ id}).space ↔ ‖p.val‖ = 1)

noncomputable local instance : Finite (lowerCone K hs).faces :=
  ((Set.toFinite (barycentricSubdivision K).faces).subset (lowerCone_faces_subset K hs)).to_subtype
noncomputable local instance : Finite (upperCone K hs).faces :=
  ((Set.toFinite (barycentricSubdivision K).faces).subset (upperCone_faces_subset K hs)).to_subtype

noncomputable def productParamEquiv : CoordinateProduct k ≃ actualOpenStar K s :=
  ((Equiv.ofBijective (extendedFactor (lowerCone K hs) (center_mem_lowerCone K hs) f)
      (bijective_extendedFactor _ _ f hf)).prodCongr
    (Equiv.ofBijective (extendedFactor (upperCone K hs) (center_mem_upperCone K hs) g)
      (bijective_extendedFactor _ _ g hg))).trans (openProductEquiv K hs)

omit [FiniteDimensional ℝ E] in
theorem productParamEquiv_apply (p : CoordinateProduct k) :
    (productParamEquiv K hs f g hf hg p : E) =
      recombine (barycentricSubdivision K) (s.centroid ℝ id)
        (extendedFactorValue (lowerCone K hs) (center_mem_lowerCone K hs) f p.1)
        (extendedFactorValue (upperCone K hs) (center_mem_upperCone K hs) g p.2) := rfl

theorem continuous_productParamEquiv : Continuous (productParamEquiv K hs f g hf hg) :=
  (openProductHomeomorph K hs).continuous.comp
    ((continuous_extendedFactor _ _ f).prodMap (continuous_extendedFactor _ _ g))

noncomputable def productParam (p : CoordinateProduct k) : E :=
  productParamEquiv K hs f g hf hg p

theorem continuous_productParam : Continuous (productParam K hs f g hf hg) :=
  continuous_subtype_val.comp (continuous_productParamEquiv K hs f g hf hg)

omit [FiniteDimensional ℝ E] in
theorem injective_productParam : Function.Injective (productParam K hs f g hf hg) :=
  Subtype.val_injective.comp (productParamEquiv K hs f g hf hg).injective

omit [FiniteDimensional ℝ E] in
theorem productParam_range : range (productParam K hs f g hf hg) = actualOpenStar K s := by
  ext x
  constructor
  · rintro ⟨p, rfl⟩
    exact (productParamEquiv K hs f g hf hg p).property
  · intro hx
    obtain ⟨p, hp⟩ := (productParamEquiv K hs f g hf hg).surjective ⟨x, hx⟩
    exact ⟨p, congrArg Subtype.val hp⟩

theorem productParam_mem_cell_iff (p : CoordinateProduct k) :
    productParam K hs f g hf hg p ∈ (derivedNeighborhoodCell K s).space ↔
      ‖p.1‖ ≤ 1 ∧ ‖p.2‖ ≤ 1 := by
  change (openProductHomeomorph K hs
    (extendedFactor (lowerCone K hs) (center_mem_lowerCone K hs) f p.1,
     extendedFactor (upperCone K hs) (center_mem_upperCone K hs) g p.2) : E) ∈ _ ↔ _
  rw [openProduct_mem_original_cell_iff]
  exact and_congr (extendedFactor_mem_dual_iff _ _ f hf p.1) (extendedFactor_mem_dual_iff _ _ g hg p.2)

theorem productParam_mem_trace_iff (p : CoordinateProduct k) :
    productParam K hs f g hf hg p ∈ lowerTrace K s ↔ ‖p.1‖ = 1 ∧ ‖p.2‖ ≤ 1 := by
  let y := extendedFactor (lowerCone K hs) (center_mem_lowerCone K hs) f p.1
  let z := extendedFactor (upperCone K hs) (center_mem_upperCone K hs) g p.2
  constructor
  · intro hp
    have hcell := (productParam_mem_cell_iff K hs f g hf hg p).mp hp.1
    have htrace := (openProduct_mem_original_trace_iff K hs (y,z)).mp hp
    have hy : (y : E) = f ⟨p.1, by simpa only [mem_closedBall, dist_zero_right] using hcell.1⟩ :=
      extendedFactor_of_le _ _ f hcell.1
    exact ⟨(hf _).mp (hy ▸ htrace.2.2), hcell.2⟩
  · rintro ⟨hside, hfree⟩
    apply (openProduct_mem_original_trace_iff K hs (y,z)).mpr
    refine ⟨(extendedFactor_mem_dual_iff _ _ f hf p.1).mpr hside.le,
      (extendedFactor_mem_dual_iff _ _ g hg p.2).mpr hfree, ?_⟩
    change extendedFactorValue (lowerCone K hs) (center_mem_lowerCone K hs) f p.1 ∈ _
    rw [extendedFactor_of_le _ _ f hside.le]
    exact (hf _).mpr hside

theorem productParam_unit_image :
    productParam K hs f g hf hg '' {p | ‖p.1‖ ≤ 1 ∧ ‖p.2‖ ≤ 1} =
      (derivedNeighborhoodCell K s).space := by
  apply Subset.antisymm
  · rintro x ⟨p, hp, rfl⟩
    exact (productParam_mem_cell_iff K hs f g hf hg p).mpr hp
  · intro x hx
    have hxopen : x ∈ actualOpenStar K s := by
      obtain ⟨hxL, hdom⟩ := (mem_dualVertex_iff_dominates _ _).mp
        ((derivedNeighborhoodCell_eq_dualCell K hs) ▸ hx)
      exact ⟨hxL, coordinate_pos_of_dominates hxL hdom⟩
    obtain ⟨p, hp⟩ := (productParam_range K hs f g hf hg).symm ▸ hxopen
    exact ⟨p, (productParam_mem_cell_iff K hs f g hf hg p).mp (hp ▸ hx), hp⟩

/-- Ambient openness uses the actual ambient dimension, not generic cone topology. -/
theorem isOpenEmbedding_productParam
    (hdim : Module.finrank ℝ E = 4) (hk : k ≤ 4) :
    IsOpenEmbedding (productParam K hs f g hf hg) := by
  have hd : Module.finrank ℝ (CoordinateProduct k) = Module.finrank ℝ E := by
    simp [CoordinateProduct, Module.finrank_prod, hdim]
    omega
  refine isOpenEmbedding_iff_continuous_injective_isOpenMap.mpr
    ⟨continuous_productParam K hs f g hf hg, injective_productParam K hs f g hf hg, ?_⟩
  intro U hU
  exact invariance_of_domain_isOpen_image_of_finrank_eq hd hU
    (continuous_productParam K hs f g hf hg).continuousOn (injective_productParam K hs f g hf hg).injOn

end EdwardsKirbyExpandedDerivedChart
