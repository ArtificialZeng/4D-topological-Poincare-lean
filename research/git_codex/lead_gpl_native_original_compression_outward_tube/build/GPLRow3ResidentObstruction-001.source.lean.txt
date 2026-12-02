import GPLCollaredTubeExtension

noncomputable section
set_option autoImplicit false

namespace Poincare4D.Thm51Rows34
open Set Metric Topology
open R2 PlacementContractR3
open FiniteBranchingPlumbingTower (LevelTree PortIndex)

/-- A point resident in the image of the original inward strip cannot have
a two-sided open chart extending its literal normalized coordinates. -/
theorem row3Rim_no_extension_of_resident {Q : LevelTree} (a : PortIndex Q 1) (u w : S1)
    (hx : row3InwardStripMap Q a (row3StripTorusPoint u w) ∈
      interior (range (row3InwardStripMap Q a)))
    (c : OpenPartialHomeomorph (ℂ × ℂ) (Complement Q))
    (hc : ((u : ℂ),(w : ℂ)) ∈ c.source)
    (hext : ∀ z : row3InwardStrip, z.val ∈ c.source → c z.val = row3InwardStripMap Q a z) :
    False := by
  let f := row3InwardStripMap Q a
  let p := row3StripTorusPoint u w
  have hs : IsOpen (Subtype.val ⁻¹' c.source : Set row3InwardStrip) :=
    c.open_source.preimage continuous_subtype_val
  obtain ⟨V,hV,hpre⟩ := (row3InwardStrip_embedding Q a).isInducing.isOpen_iff.mp hs
  have hpV : f p ∈ V := by
    change p ∈ f ⁻¹' V
    rw [hpre]
    exact hc
  let ray : ℝ → ℂ × ℂ := fun t => (t • (u : ℂ),(w : ℂ))
  have hRay : Continuous ray := (continuous_id.smul continuous_const).prodMk continuous_const
  have h1 : ray 1 = p.val := by simp [ray,p,row3StripTorusPoint]
  have hsource : ∀ᶠ t in 𝓝 (1 : ℝ), ray t ∈ c.source :=
    hRay.continuousAt.preimage_mem_nhds (c.open_source.mem_nhds (h1 ▸ hc))
  have hnear : ∀ᶠ t in 𝓝 (1 : ℝ), c (ray t) ∈ V ∩ interior (range f) := by
    have hs' : ray 1 ∈ c.source := h1 ▸ hc
    have hAt := ((c.continuousOn.continuousAt (c.open_source.mem_nhds hs')).comp hRay.continuousAt)
    apply hAt.preimage_mem_nhds ((hV.inter isOpen_interior).mem_nhds ?_)
    change c (ray 1) ∈ V ∩ interior (range f)
    rw [h1, hext p hc]
    exact ⟨hpV,hx⟩
  obtain ⟨ε,hε,hsub⟩ := Metric.mem_nhds_iff.mp (hsource.and hnear)
  let t : ℝ := 1 + ε / 2
  have ht : 1 < t := by dsimp [t]; linarith
  have hball : t ∈ ball (1 : ℝ) ε := by
    rw [mem_ball, Real.dist_eq, show t - 1 = ε / 2 by dsimp [t]; ring, abs_of_pos (half_pos hε)]
    exact half_lt_self hε
  have h := hsub hball
  obtain ⟨z,hz⟩ := interior_subset h.2.2
  have hzsrc : z.val ∈ c.source := by
    change z ∈ Subtype.val ⁻¹' c.source
    rw [← hpre]
    change f z ∈ V
    rw [hz]
    exact h.2.1
  have heq : z.val = ray t := c.injOn hzsrc h.1 ((hext z hzsrc).trans hz)
  have hnorm := z.property.1
  change ‖z.val.1‖ ≤ 1 at hnorm
  rw [heq] at hnorm
  change ‖t • (u : ℂ)‖ ≤ 1 at hnorm
  rw [norm_smul, mem_sphere_zero_iff_norm.mp u.property, mul_one,
    Real.norm_of_nonneg (by linarith)] at hnorm
  exact (not_le_of_gt ht) hnorm

end Poincare4D.Thm51Rows34
