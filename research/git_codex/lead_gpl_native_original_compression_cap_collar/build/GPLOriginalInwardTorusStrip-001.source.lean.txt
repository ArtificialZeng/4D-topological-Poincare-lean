import GPLCompressionRoundedHomotopy
import R3v2Transfer

noncomputable section
set_option autoImplicit false
open Set Metric Topology
namespace Poincare4D.Thm51Rows34
open R2 PlacementContractR3
open FiniteBranchingPlumbingTower (LevelTree PortIndex)
open GlobalSelfPlumbing (normalRadius portRadius)

/-- Normalized coordinates of the actual part of the plumbing cross
on the inward side of the distinguished torus. The two radial
parameters can vary independently. -/
def row3InwardStrip : Set (ℂ × ℂ) :=
  {z | ‖z.1‖ ≤ 1 ∧ ‖z.2‖ ≤ 4 / 3 ∧ z.1 ≠ 0 ∧ z.2 ≠ 0}

private def stripScale : (ℂ × ℂ) ≃ₜ (ℂ × ℂ) where
  toFun z := (normalRadius • z.1, ThreeStageMeridian.faceRadius • z.2)
  invFun z := ((normalRadius⁻¹ : ℝ) • z.1, (ThreeStageMeridian.faceRadius⁻¹ : ℝ) • z.2)
  left_inv z := by
    have h₁ : normalRadius ≠ 0 := by norm_num [normalRadius]
    have h₂ : ThreeStageMeridian.faceRadius ≠ 0 := by
      norm_num [ThreeStageMeridian.faceRadius, BoundaryPeriodicLocal.gap, normalRadius]
    apply Prod.ext
    · change (normalRadius⁻¹ : ℝ) • (normalRadius • z.1) = z.1
      rw [smul_smul, inv_mul_cancel₀ h₁, one_smul]
    · change (ThreeStageMeridian.faceRadius⁻¹ : ℝ) • (ThreeStageMeridian.faceRadius • z.2) = z.2
      rw [smul_smul, inv_mul_cancel₀ h₂, one_smul]
  right_inv z := by
    have h₁ : normalRadius ≠ 0 := by norm_num [normalRadius]
    have h₂ : ThreeStageMeridian.faceRadius ≠ 0 := by
      norm_num [ThreeStageMeridian.faceRadius, BoundaryPeriodicLocal.gap, normalRadius]
    apply Prod.ext
    · change normalRadius • ((normalRadius⁻¹ : ℝ) • z.1) = z.1
      rw [smul_smul, mul_inv_cancel₀ h₁, one_smul]
    · change ThreeStageMeridian.faceRadius • ((ThreeStageMeridian.faceRadius⁻¹ : ℝ) • z.2) = z.2
      rw [smul_smul, mul_inv_cancel₀ h₂, one_smul]
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

private theorem stripScale_mem (p : row3InwardStrip) :
    stripScale p.val ∈ KinkyPlumbing.closedCrossSet normalRadius portRadius := by
  right
  constructor
  · change ‖normalRadius • p.val.1‖ ≤ normalRadius
    rw [norm_smul, Real.norm_of_nonneg (by norm_num [normalRadius])]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left p.property.1 (by norm_num [normalRadius])
  · change ‖ThreeStageMeridian.faceRadius • p.val.2‖ ≤ portRadius
    have hp := p.property.2.1
    rw [norm_smul, Real.norm_of_nonneg (by norm_num
      [ThreeStageMeridian.faceRadius, BoundaryPeriodicLocal.gap, normalRadius])]
    norm_num [ThreeStageMeridian.faceRadius, BoundaryPeriodicLocal.gap, normalRadius] at *
    linarith

private def stripPatch (negative : Bool) : C(row3InwardStrip, GlobalSelfPlumbing.LocalPatch negative) :=
  ⟨fun p => (KinkyPlumbing.closedPlumbingHomeomorph negative
    (by norm_num : normalRadius ≤ portRadius)).symm ⟨stripScale p.val, stripScale_mem p⟩,
    (KinkyPlumbing.closedPlumbingHomeomorph negative _).symm.continuous.comp
      ((stripScale.continuous.comp continuous_subtype_val).subtype_mk stripScale_mem)⟩

private theorem stripPatch_realization (negative : Bool) (p : row3InwardStrip) :
    KinkyPlumbing.closedRealization negative (by norm_num : normalRadius ≤ portRadius)
      (stripPatch negative p) = stripScale p.val := by
  change ((KinkyPlumbing.closedPlumbingHomeomorph negative _)
    ((KinkyPlumbing.closedPlumbingHomeomorph negative _).symm ⟨_, _⟩)).val = _
  rw [Homeomorph.apply_symm_apply]

private theorem stripPatch_off_core {n : ℕ} (s : Fin n → Bool) (k : Fin n) (p : row3InwardStrip) :
    FiniteKinkPlumbing.localInclusion s k (stripPatch (s k) p) ∉ FiniteKinkRetraction.coreSet s := by
  apply ThreeStageMeridian.local_not_core
  · rw [stripPatch_realization]
    change normalRadius • p.val.1 ≠ (0 : ℂ)
    exact smul_ne_zero (by norm_num [normalRadius] : normalRadius ≠ 0) p.property.2.2.1
  · rw [stripPatch_realization]
    change ThreeStageMeridian.faceRadius • p.val.2 ≠ (0 : ℂ)
    exact smul_ne_zero (by norm_num [ThreeStageMeridian.faceRadius, BoundaryPeriodicLocal.gap,
      normalRadius] : ThreeStageMeridian.faceRadius ≠ 0) p.property.2.2.2

/-- Actual read of the inward strip in the corrected Row3 complement
for the same marked kink, using the signed local plumbing realization. -/
def row3InwardStripMap (Q : LevelTree) (a : PortIndex Q 1) :
    C(row3InwardStrip, Complement Q) := by
  let q p := FiniteKinkPlumbing.localInclusion (Q.sign 1 a.1) a.2
    (stripPatch (Q.sign 1 a.1 a.2) p)
  let f := fun p => blockIn Q 2 1 one_le_two a.1 (q p)
  have hm (p : row3InwardStrip) : f p ∉ lowerSpine (SpinesR3Assembly.finiteSpines Q 2) 1 := by
    intro hp
    let x := CassonDesignRealization.ArbitraryTree.InfiniteCorrected.blockIn Q 1 a.1 (q p)
    have hx := ThreeStageMeridian.child_mem Q a.1 (q p) (stripPatch_off_core (Q.sign 1 a.1) a.2 p)
    apply hx.2
    apply spine_pullback Q x (f p)
    · rwa [r2_spines_eq]
    · exact compare_block Q 1 a.1 (q p)
  have hf : Continuous f :=
    (blockIn Q 2 1 one_le_two a.1).continuous.comp
      ((FiniteKinkPlumbing.isClosedEmbedding_localsInclusion (Q.sign 1 a.1)).continuous.comp
        (continuous_sigmaMk.comp (stripPatch (Q.sign 1 a.1 a.2)).continuous))
  exact ⟨fun p => ⟨f p, hm p⟩, hf.subtype_mk hm⟩

/-- The map is an embedding of the actual one-sided strip. In particular
it gives a homeomorphism onto its image. -/
theorem row3InwardStrip_embedding (Q : LevelTree) (a : PortIndex Q 1) :
    IsEmbedding (row3InwardStripMap Q a) := by
  let scaled (p : row3InwardStrip) : KinkyPlumbing.closedCrossSet normalRadius portRadius :=
    ⟨stripScale p.val, stripScale_mem p⟩
  have hc : Continuous scaled :=
    (stripScale.continuous.comp continuous_subtype_val).subtype_mk stripScale_mem
  have hs : IsEmbedding (Subtype.val ∘ scaled) := stripScale.isEmbedding.comp IsEmbedding.subtypeVal
  have hscaled : IsEmbedding scaled := IsEmbedding.of_comp hc continuous_subtype_val hs
  have hl : IsEmbedding (stripPatch (Q.sign 1 a.1 a.2)) :=
    (KinkyPlumbing.closedPlumbingHomeomorph _ (by norm_num : normalRadius ≤ portRadius)).symm.isEmbedding.comp hscaled
  have hblock : IsEmbedding (Subtype.val ∘ blockIn Q 2 1 one_le_two a.1) :=
    (CassonDesignRealization.ArbitraryTree.isClosedEmbedding_nodeBlock Q 1 a.1).isEmbedding
  have hb : IsEmbedding (blockIn Q 2 1 one_le_two a.1) :=
    IsEmbedding.of_comp (blockIn Q 2 1 one_le_two a.1).continuous continuous_subtype_val hblock
  have h : IsEmbedding (Subtype.val ∘ row3InwardStripMap Q a) :=
    hb.comp ((FiniteKinkPlumbing.isClosedEmbedding_localsInclusion (Q.sign 1 a.1)).isEmbedding.comp
      (IsEmbedding.sigmaMk.comp hl))
  exact IsEmbedding.of_comp (row3InwardStripMap Q a).continuous continuous_subtype_val h

def row3StripTorusPoint (u w : S1) : row3InwardStrip :=
  ⟨((u : ℂ), (w : ℂ)), by
    have hu := mem_sphere_zero_iff_norm.mp u.property
    have hw := mem_sphere_zero_iff_norm.mp w.property
    refine ⟨hu.le, by rw [hw]; norm_num, ?_, ?_⟩
    · exact norm_ne_zero_iff.mp (by rw [hu]; exact one_ne_zero)
    · exact norm_ne_zero_iff.mp (by rw [hw]; exact one_ne_zero)⟩

/-- The literal torus of *any frozen* Row3Output is recovered on the
outer marked torus of this strip. -/
theorem row3InwardStrip_torus_read {Q : LevelTree}
    (R : Row3Output (SpinesR3Assembly.finiteSpines Q 2)) (a : PortIndex Q 1) (u w : S1) :
    row3InwardStripMap Q a (row3StripTorusPoint u w) = R.torus a.1 a.2 (u,w) := by
  have he : stripPatch (Q.sign 1 a.1 a.2) (row3StripTorusPoint u w) =
      torusPatch (Q.sign 1 a.1 a.2) (u,w) := by
    apply (KinkyPlumbing.closedPlumbingHomeomorph _ (by norm_num : normalRadius ≤ portRadius)).injective
    apply Subtype.ext
    change KinkyPlumbing.closedRealization _ _ _ = KinkyPlumbing.closedRealization _ _ _
    rw [stripPatch_realization, torusPatch_realization]
    rfl
  apply Subtype.ext
  rw [R.torus_eq]
  change blockIn Q 2 1 one_le_two a.1
    (FiniteKinkPlumbing.localInclusion (Q.sign 1 a.1) a.2 (stripPatch _ (row3StripTorusPoint u w))) = _
  rw [he]
  rfl

/-- In both signs of the plumbing, the same realization formula has
no point with outward first radius and the second radius held at the
designated torus face. -/
theorem row3Outward_coordinates_not_in_cross (u w : S1) {r : ℝ} (hr : 1 < r) :
    (normalRadius • (r • (u : ℂ)), ThreeStageMeridian.faceRadius • (w : ℂ)) ∉
      KinkyPlumbing.closedCrossSet normalRadius portRadius := by
  have hx : normalRadius < ‖normalRadius • (r • (u : ℂ))‖ := by
    rw [norm_smul, norm_smul, mem_sphere_zero_iff_norm.mp u.property, mul_one,
      Real.norm_of_nonneg (by linarith : 0 ≤ r)]
    norm_num [normalRadius] at *
    linarith
  have hy : normalRadius < ‖ThreeStageMeridian.faceRadius • (w : ℂ)‖ := by
    rw [norm_smul, mem_sphere_zero_iff_norm.mp w.property, mul_one]
    norm_num [ThreeStageMeridian.faceRadius, BoundaryPeriodicLocal.gap, normalRadius]
  rintro (h | h)
  · exact (not_le_of_gt hy) h.2
  · exact (not_le_of_gt hx) h.1

end Poincare4D.Thm51Rows34
