import IdealHandleTargets
import FlatCellNeighborhood
import Mathlib.Analysis.Convex.GaugeRescale
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

noncomputable section
set_option autoImplicit false
namespace Poincare4D.IdealHandleModel
open Set Metric Topology Function Filter
open Poincare4D.BingShrinking (E4 IsFlatFourCell IsFlatCellOf)

/-- The underlying closed product cell in the ambient complex coordinate space. -/
def centralProduct : Set (ℂ × ℂ) := closedBall (0 : ℂ) 3 ×ˢ closedBall (0 : ℂ) 1

theorem centralProduct_compact : IsCompact centralProduct :=
  (isCompact_closedBall (0 : ℂ) 3).prod (isCompact_closedBall (0 : ℂ) 1)

theorem centralProduct_convex : Convex ℝ centralProduct :=
  (convex_closedBall (0 : ℂ) 3).prod (convex_closedBall (0 : ℂ) 1)

theorem centralProduct_nhds : centralProduct ∈ 𝓝 (0 : ℂ × ℂ) := by
  exact prod_mem_nhds (closedBall_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 3))
    (closedBall_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1))

/-- A real linear coordinate equivalence; no assertion about the two norms is used. -/
def handleCoordinates : E4 ≃L[ℝ] (ℂ × ℂ) :=
  ContinuousLinearEquiv.ofFinrankEq (by
    simp [E4, Module.finrank_prod, Complex.finrank_real_complex])

/-- The WHOLE round closed four-ball is sent onto the WHOLE product of disks. -/
theorem exists_product_ball_homeomorph :
    ∃ h : E4 ≃ₜ (ℂ × ℂ), h '' closedBall (0 : E4) 1 = centralProduct := by
  let L := handleCoordinates
  let C : Set E4 := L ⁻¹' centralProduct
  have hc : IsCompact C := L.toHomeomorph.isCompact_preimage.mpr centralProduct_compact
  have hconv : Convex ℝ C := centralProduct_convex.linear_preimage L.toLinearMap
  have hzero : C ∈ 𝓝 (0 : E4) := by
    exact L.continuous.continuousAt.preimage_mem_nhds (by simpa using centralProduct_nhds)
  obtain ⟨r, _, hr, _⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall
    hconv ⟨0, mem_interior_iff_mem_nhds.mpr hzero⟩ hc.isBounded
  rw [hc.isClosed.closure_eq] at hr
  have hs : r.symm '' closedBall (0 : E4) 1 = C := by
    rw [← hr, image_image]
    simp only [Homeomorph.symm_apply_apply]
    exact image_id C
  refine ⟨r.symm.trans L.toHomeomorph, ?_⟩
  change (fun x => L (r.symm x)) '' closedBall (0 : E4) 1 = centralProduct
  rw [← image_image, hs]
  exact L.toHomeomorph.image_preimage centralProduct

/-- The cell has room on both disk factors inside the retained handle. -/
theorem centralProduct_subset_interiorHandle :
    centralProduct ⊆ {z : ℂ × ℂ | ‖z.1‖ < 4 ∧ ‖z.2‖ < 4} := by
  intro z hz
  have hb := mem_closedBall_zero_iff.mp hz.1
  have hn := mem_closedBall_zero_iff.mp hz.2
  constructor <;> linarith

/-- A whole-space flat chart into H. Compression preserves the closed ball setwise. -/
theorem typeIIIFlat_holds : typeIIIFlatTarget := by
  obtain ⟨h, hh⟩ := exists_product_ball_homeomorph
  let V : Set (ℂ × ℂ) := {z | ‖z.1‖ < 4 ∧ ‖z.2‖ < 4}
  have hV : IsOpen V := (isOpen_lt continuous_fst.norm continuous_const).inter
    (isOpen_lt continuous_snd.norm continuous_const)
  have hBV : closedBall (0 : E4) 1 ⊆ h ⁻¹' V := by
    intro x hx
    exact centralProduct_subset_interiorHandle (hh ▸ mem_image_of_mem h hx)
  obtain ⟨f, hf, hfV, hfB⟩ := Poincare4D.FlatCellNeighborhood.exists_compression
    (hV.preimage h.continuous) hBV
  have hm : ∀ x : E4, h (f x) ∈ handleSet := by
    intro x
    have hx := hfV (mem_range_self x)
    exact ⟨hx.1.le, hx.2⟩
  let φ : E4 → Handle := fun x => ⟨h (f x), hm x⟩
  have hcont : Continuous φ := (h.continuous.comp hf.continuous).subtype_mk _
  have hinj : Injective φ := by
    intro x y he
    exact hf.injective (h.injective (congrArg Subtype.val he))
  have hopen : IsOpenMap φ := (h.isOpenMap.comp hf.isOpenMap).subtype_mk hm
  change IsFlatCellOf (univ : Set E4) typeIII
  refine ⟨φ, IsOpenEmbedding.of_continuous_injective_isOpenMap hcont hinj hopen, ?_⟩
  rw [univ_inter]
  have himage : (fun x => h (f x)) '' closedBall (0 : E4) 1 = centralProduct := by
    rw [← image_image, hfB, hh]
  ext z
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hp := himage ▸ mem_image_of_mem (fun x => h (f x)) hx
    exact ⟨mem_closedBall_zero_iff.mp hp.1, mem_closedBall_zero_iff.mp hp.2⟩
  · intro hz
    have hp : (z : ℂ × ℂ) ∈ centralProduct :=
      ⟨mem_closedBall_zero_iff.mpr hz.1, mem_closedBall_zero_iff.mpr hz.2⟩
    obtain ⟨x, hx, he⟩ := himage.symm ▸ hp
    exact ⟨x, hx, Subtype.ext he⟩

end Poincare4D.IdealHandleModel
