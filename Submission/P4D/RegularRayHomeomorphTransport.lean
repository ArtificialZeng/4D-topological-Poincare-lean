import Submission.P4D.Port436
import Submission.P4D.AnchoredTubeGeometry

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


/-! Exact transport of the literal regular-ray chart and its WHOLE chart domains.
The same-space construction already exists as ambientExtend; this extends it to
arbitrary ambient homeomorphisms and supplies the exact inverse-restoration APIs. -/
noncomputable section
set_option autoImplicit false
open Set Topology
namespace LashofTubeAssembly.AnchoredFlatChartFamily.RegularRayChart
variable {M N Q : Type*} [TopologicalSpace M] [TopologicalSpace N]
  [TopologicalSpace Q] {k : ℕ}

/-- Compose the actual full chart and ray with an actual ambient homeomorphism. -/
def mapHomeomorph (r : RegularRayChart M k) (H : M ≃ₜ N) : RegularRayChart N k where
  F := H ∘ r.F
  ray := H ∘ r.ray
  openEmbedding := H.isOpenEmbedding.comp r.openEmbedding
  properHalf := H.isProperMap.comp r.properHalf
  axis := fun t ht => congrArg H (r.axis t ht)

@[simp] theorem mapHomeomorph_F (r : RegularRayChart M k) (H : M ≃ₜ N) (x) :
    (r.mapHomeomorph H).F x = H (r.F x) := rfl

@[simp] theorem mapHomeomorph_ray (r : RegularRayChart M k) (H : M ≃ₜ N) (t) :
    (r.mapHomeomorph H).ray t = H (r.ray t) := rfl

@[simp] theorem mapHomeomorph_center (r : RegularRayChart M k) (H : M ≃ₜ N) :
    (r.mapHomeomorph H).center = H r.center := rfl

/-- The new domain is the image of the WHOLE old chart domain, not merely its tube. -/
theorem mapHomeomorph_chartDomain (r : RegularRayChart M k) (H : M ≃ₜ N) :
    (r.mapHomeomorph H).chartDomain = H '' r.chartDomain := by
  change range (H ∘ r.F) = H '' range r.F
  exact Set.range_comp H r.F

/-- Literal full-range formula for consumers using Set.range directly. -/
theorem mapHomeomorph_range (r : RegularRayChart M k) (H : M ≃ₜ N) :
    range (r.mapHomeomorph H).F = H '' range r.F := by
  change range (H ∘ r.F) = H '' range r.F
  exact Set.range_comp H r.F

theorem mapHomeomorph_tube (r : RegularRayChart M k) (H : M ≃ₜ N) :
    (r.mapHomeomorph H).tube = H '' r.tube := by
  change range (H ∘ (fun x : ↥(LashofTubeAssembly.HalfSpace k) => r.F x.1)) =
    H '' range (fun x : ↥(LashofTubeAssembly.HalfSpace k) => r.F x.1)
  exact Set.range_comp _ _

@[simp] theorem mapHomeomorph_refl (r : RegularRayChart M k) :
    r.mapHomeomorph (Homeomorph.refl M) = r := by cases r; rfl

@[simp] theorem mapHomeomorph_trans (r : RegularRayChart M k)
    (H : M ≃ₜ N) (G : N ≃ₜ Q) :
    (r.mapHomeomorph H).mapHomeomorph G = r.mapHomeomorph (H.trans G) := rfl

/-- In the same space this is exactly the pre-existing geometric construction. -/
theorem mapHomeomorph_eq_ambientExtend (r : RegularRayChart M k) (H : M ≃ₜ M) :
    r.mapHomeomorph H = r.ambientExtend H := rfl

/-- Applying the inverse homeomorphism restores the ORIGINAL prescribed center. -/
theorem mapHomeomorph_symm_center_of_eq (r : RegularRayChart N k)
    (H : M ≃ₜ N) (q : M) (hr : r.center = H q) :
    (r.mapHomeomorph H.symm).center = q := by
  rw [mapHomeomorph_center, hr, H.symm_apply_apply]

/-- Whole-domain local finiteness is transported, with no tube-only weakening. -/
theorem locallyFinite_mapHomeomorph_chartDomain {ι : Type*}
    (R : ι → RegularRayChart M k) (H : M ≃ₜ N)
    (hLF : LocallyFinite (fun i => (R i).chartDomain)) :
    LocallyFinite (fun i => ((R i).mapHomeomorph H).chartDomain) := by
  have h := LashofTubeAssembly.AnchoredFlatChartFamily.LocallyFinite.image_homeomorph hLF H
  simpa only [mapHomeomorph_chartDomain] using h

/-- Whole-domain disjointness is transported by the actual ambient injection. -/
theorem disjoint_mapHomeomorph_chartDomain {ι : Type*}
    (R : ι → RegularRayChart M k) (H : M ≃ₜ N)
    (hdisj : ∀ i j, i ≠ j → Disjoint (R i).chartDomain (R j).chartDomain) :
    ∀ i j, i ≠ j → Disjoint ((R i).mapHomeomorph H).chartDomain
      ((R j).mapHomeomorph H).chartDomain := by
  intro i j hij
  rw [mapHomeomorph_chartDomain, mapHomeomorph_chartDomain, Set.disjoint_left]
  rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hyx⟩
  exact Set.disjoint_left.mp (hdisj i j hij) hx (H.injective hyx ▸ hy)

/-- The same preservation statement for the whole closed tubes. -/
theorem locallyFinite_mapHomeomorph_tube {ι : Type*}
    (R : ι → RegularRayChart M k) (H : M ≃ₜ N)
    (hLF : LocallyFinite (fun i => (R i).tube)) :
    LocallyFinite (fun i => ((R i).mapHomeomorph H).tube) := by
  have h := LashofTubeAssembly.AnchoredFlatChartFamily.LocallyFinite.image_homeomorph hLF H
  simpa only [mapHomeomorph_tube] using h

/-- Identity and a genuinely nonidentity translating ambient map use the same model. -/
theorem translated_model_center (k : ℕ) :
    ((modelRegularRayChart k).mapHomeomorph
      (Homeomorph.addRight ((2 : ℝ), (0 : EuclideanSpace ℝ (Fin k))))).center = (3, 0) := by
  change ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin k))) + (2, 0) = (3, 0)
  exact Prod.ext (by norm_num) (by simp)

theorem translated_model_center_ne_original (k : ℕ) :
    ((modelRegularRayChart k).mapHomeomorph
      (Homeomorph.addRight ((2 : ℝ), (0 : EuclideanSpace ℝ (Fin k))))).center ≠
      (modelRegularRayChart k).center := by
  rw [translated_model_center]
  intro h
  have hfst := congrArg Prod.fst h
  norm_num [center, modelRegularRayChart] at hfst
end LashofTubeAssembly.AnchoredFlatChartFamily.RegularRayChart

namespace RegularRayHomeomorphTransport
abbrev E4 := EuclideanSpace ℝ (Fin 4)
abbrev P0 := ({0}ᶜ : Set E4)
open LashofTubeAssembly.AnchoredFlatChartFamily

/-- An exterior-fixed homeomorphism cannot send the inverse of a bounded point
outside a larger bound. No properness or radial-form assumption on H is needed. -/
theorem norm_symm_le_of_fixed_exterior (H : P0 ≃ₜ P0) {R S : ℝ}
    (hRS : R ≤ S) (hfix : ∀ x : P0, R ≤ ‖(x : E4)‖ → H x = x)
    (x : P0) (hx : ‖(x : E4)‖ ≤ S) : ‖(H.symm x : E4)‖ ≤ S := by
  by_cases h : R ≤ ‖(H.symm x : E4)‖
  · have he : x = H.symm x := (H.apply_symm_apply x).symm.trans (hfix (H.symm x) h)
    simpa only [← he] using hx
  · exact (lt_of_not_ge h).le.trans hRS

/-- Inverse restoration retains a common bound on the FULL chart image. -/
theorem mapHomeomorph_symm_full_bound {ι : Type*} {k : ℕ}
    (r : ι → RegularRayChart P0 k) (H : P0 ≃ₜ P0) {R S : ℝ}
    (hRS : R ≤ S) (hfix : ∀ x : P0, R ≤ ‖(x : E4)‖ → H x = x)
    (hbound : ∀ i x, ‖((r i).F x : E4)‖ ≤ S) :
    ∀ i x, ‖(((r i).mapHomeomorph H.symm).F x : E4)‖ ≤ S := by
  intro i x
  exact norm_symm_le_of_fixed_exterior H hRS hfix ((r i).F x) (hbound i x)

/-- Literal radii needed after the actual DS012 radialization. -/
theorem mapHomeomorph_symm_unit_margin {ι : Type*} {k : ℕ}
    (r : ι → RegularRayChart P0 k) (H : P0 ≃ₜ P0)
    (hfix : ∀ x : P0, 5 / 16 ≤ ‖(x : E4)‖ → H x = x)
    (hbound : ∀ i x, ‖((r i).F x : E4)‖ ≤ 1) :
    ∀ i x, ‖(((r i).mapHomeomorph H.symm).F x : E4)‖ ≤ 1 :=
  mapHomeomorph_symm_full_bound r H (by norm_num) hfix hbound
end RegularRayHomeomorphTransport
