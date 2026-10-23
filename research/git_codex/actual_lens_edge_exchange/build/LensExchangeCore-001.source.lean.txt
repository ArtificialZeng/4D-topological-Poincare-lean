import LensExchangeTarget

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff
namespace Poincare4D.ActualLensEdgeExchange
open WholeWhitneyCollar

theorem contDiff_sigma : ContDiff ℝ ∞ sigma :=
  contDiff_fst.prodMk ((contDiff_fst.mul (contDiff_const.sub contDiff_fst)).sub contDiff_snd)

theorem sigma_involutive : Involutive sigma := by
  intro z
  apply Prod.ext <;> simp [sigma]

/-- A genuine global smooth involution with exactly the prescribed polynomial map. -/
def edgeExchangeDiffeomorph : Plane ≃ₘ[ℝ] Plane where
  toFun := sigma
  invFun := sigma
  left_inv := sigma_involutive
  right_inv := sigma_involutive
  contMDiff_toFun := contDiff_sigma.contMDiff
  contMDiff_invFun := contDiff_sigma.contMDiff

@[simp] theorem sigma_diam (t : ℝ) : sigma (diam t) = upper t := by
  simp [sigma, diam, upper]

@[simp] theorem sigma_upper (t : ℝ) : sigma (upper t) = diam t := by
  simp [sigma, diam, upper]

@[simp] theorem sigma_corner_zero : sigma (diam 0) = diam 0 := by
  simp [sigma, diam]

@[simp] theorem sigma_corner_one : sigma (diam 1) = diam 1 := by
  simp [sigma, diam]

theorem sigma_mem_lens_iff (z : Plane) : sigma z ∈ lens ↔ z ∈ lens := by
  change (z.1 ∈ Icc (0:ℝ) 1 ∧ z.1*(1-z.1)-z.2 ∈ Icc 0 (z.1*(1-z.1))) ↔
    (z.1 ∈ Icc (0:ℝ) 1 ∧ z.2 ∈ Icc 0 (z.1*(1-z.1)))
  constructor
  · rintro ⟨hx,hy0,hy1⟩
    exact ⟨hx, by linarith, by linarith⟩
  · rintro ⟨hx,hy0,hy1⟩
    exact ⟨hx, by linarith, by linarith⟩

theorem sigma_preimage_lens : sigma ⁻¹' lens = lens := by
  ext z
  exact sigma_mem_lens_iff z

theorem sigma_image_lens : sigma '' lens = lens := by
  ext z
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact (sigma_mem_lens_iff y).mpr hy
  · intro hz
    exact ⟨sigma z, (sigma_mem_lens_iff z).mpr hz, sigma_involutive z⟩

theorem sigma_image_interior : sigma '' interior lens = interior lens := by
  have h := edgeExchangeDiffeomorph.toHomeomorph.image_interior lens
  change sigma '' interior lens = interior (sigma '' lens) at h
  simpa only [sigma_image_lens] using h

theorem sigma_image_frontier : sigma '' frontier lens = frontier lens := by
  have h := edgeExchangeDiffeomorph.toHomeomorph.image_frontier lens
  change sigma '' frontier lens = frontier (sigma '' lens) at h
  simpa only [sigma_image_lens] using h

theorem sigma_preimage_interior : sigma ⁻¹' interior lens = interior lens := by
  have h := edgeExchangeDiffeomorph.toHomeomorph.preimage_interior lens
  change sigma ⁻¹' interior lens = interior (sigma ⁻¹' lens) at h
  simpa only [sigma_preimage_lens] using h

theorem sigma_preimage_frontier : sigma ⁻¹' frontier lens = frontier lens := by
  have h := edgeExchangeDiffeomorph.toHomeomorph.preimage_frontier lens
  change sigma ⁻¹' frontier lens = frontier (sigma ⁻¹' lens) at h
  simpa only [sigma_preimage_lens] using h

theorem composition_images {X : Type*} (β : Plane → X) :
    (β ∘ sigma) '' lens = β '' lens ∧
    (β ∘ sigma) '' interior lens = β '' interior lens ∧
    (β ∘ sigma) '' frontier lens = β '' frontier lens := by
  simp only [Set.image_comp, sigma_image_lens, sigma_image_interior, sigma_image_frontier,
    and_self]

theorem lensEdgeExchangeTarget_holds : lensEdgeExchangeTarget := by
  exact ⟨contDiff_sigma, sigma_involutive, ⟨edgeExchangeDiffeomorph, rfl, rfl⟩,
    fun t => ⟨sigma_diam t, sigma_upper t⟩, sigma_corner_zero, sigma_corner_one,
    sigma_image_lens, sigma_image_interior, sigma_image_frontier,
    sigma_preimage_lens, sigma_preimage_interior, sigma_preimage_frontier,
    fun _ β => composition_images β⟩

end Poincare4D.ActualLensEdgeExchange
