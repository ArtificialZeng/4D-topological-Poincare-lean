import A9YCurvatureObstruction
import A9YNegativeSeamReadR2
import A9YPinsR2

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option linter.style.haveILetI false
open Set Metric Topology Filter
open scoped Manifold ContDiff

namespace Poincare4D.A9Y
open PlacementContractR3 Thm51Rows34 Thm51Rows34.R2
open FiniteBranchingPlumbingTower (LevelTree Vertex PortIndex childCount)
open A9X

/-- General refutation of `Row3GeometryR32 Q S B` whenever `S` has `SeamRead S` and a negative port
has its middle attaching point outside the bend neighbourhood `B a`. -/
theorem negativePort_attaching_obstruction {Q : LevelTree} (S : SmoothStage Q 2) (hS : SeamRead S)
    (B : BendNeighborhoodR32 Q) (a : PortIndex Q 1)
    (hneg : Q.sign 1 a.1 a.2 = true) (hOff : negativeMiddleAttachingSource a ∉ B a) :
    IsEmpty (Row3GeometryR32 Q S B) := by
  obtain ⟨w, rfl⟩ := (Q.children 1).surjective a
  refine ⟨fun E => ?_⟩
  letI := S.charts
  letI := S.manifold
  let a := Q.children 1 w
  let z₀ := negativeMiddleAttachingSource a
  let I := E.core_immersion a
  let s := I.source.chart z₀
  let p₀ := s z₀
  have hz₀_reg : z₀ ∈ I.source.regular := (E.core_regular a).symm ▸ mem_univ z₀
  have hz₀_src : z₀ ∈ s.source := I.source.mem_source z₀ hz₀_reg
  have hp₀_tgt : p₀ ∈ s.target := s.map_source hz₀_src
  have hfix : ∀ z, z ∉ B a → E.core a z = actualExtendedCore Q a z := fun z hz =>
    (E.core_track_one a z).symm.trans (E.core_track_fixed a 1 z hz)
  obtain ⟨φ, q₀, hq₀_src, hq₀_im, hq₀_val, hread⟩ := negativeMiddle_attaching_read S hS w hneg
  have hφ_eq : φ q₀ = (E.core a z₀).val := hq₀_val.trans (congrArg Subtype.val (hfix z₀ hOff).symm)
  obtain ⟨hN, hiN⟩ := stageCoreSheet_regular E.compatible I z₀ hz₀_reg φ q₀ hq₀_src hφ_eq
  let N : Plane → FourSpace := fun x => φ.symm (E.core a (s.symm x)).val
  have hNp₀ : N p₀ = q₀ := by
    change φ.toOpenPartialHomeomorph.symm (E.core a (s.symm (s z₀))).val = q₀
    rw [s.left_inv hz₀_src, ← hφ_eq]
    exact φ.toOpenPartialHomeomorph.left_inv hq₀_src
  have hcont_s : ContinuousAt s.symm p₀ := s.continuousAt_symm hp₀_tgt
  have hsymm_p₀ : s.symm p₀ = z₀ := s.left_inv hz₀_src
  have hB_near : ∀ᶠ x in 𝓝 p₀, s.symm x ∉ B a := by
    have hmem : (B a)ᶜ ∈ 𝓝 (s.symm p₀) := by
      rw [hsymm_p₀]
      exact (E.bend_closed a).isOpen_compl.mem_nhds hOff
    exact hcont_s.preimage_mem_nhds hmem
  have hR_near : ∀ᶠ x in 𝓝 p₀,
      ∃ q ∈ φ.source, φ q = (actualExtendedCore Q a (s.symm x)).val ∧
        q.2.im = 0 ∧ (0 ≤ q.1.im → q.2.re = 0) ∧
        (q.1.im < 0 → -(3 / 2 : ℝ) * q.1.im ^ 2 ≤ q.2.re ∧ q.2.re ≤ -(1 / 10 : ℝ) * q.1.im ^ 2) := by
    have hmem : {z : Plane |
      ∃ q ∈ φ.source, φ q = (actualExtendedCore Q a z).val ∧
        q.2.im = 0 ∧ (0 ≤ q.1.im → q.2.re = 0) ∧
        (q.1.im < 0 → -(3 / 2 : ℝ) * q.1.im ^ 2 ≤ q.2.re ∧ q.2.re ≤ -(1 / 10 : ℝ) * q.1.im ^ 2)} ∈ 𝓝 (s.symm p₀) := by
      rw [hsymm_p₀]
      exact hread
    exact hcont_s.preimage_mem_nhds hmem
  apply c2_halfplane_quadratic_obstruction N p₀ (c := 1 / 10) (C := 3 / 2)
    (by norm_num) (by norm_num) hN hiN (by rw [hNp₀]; exact hq₀_im)
  filter_upwards [hB_near, hR_near] with x hxB ⟨q, hq_src, hq_val, hq_im2, hq_pos, hq_neg⟩
  have hNx : N x = q := by
    change φ.toOpenPartialHomeomorph.symm (E.core a (s.symm x)).val = q
    rw [hfix _ hxB, ← hq_val]
    exact φ.toOpenPartialHomeomorph.left_inv hq_src
  rw [hNx]
  exact ⟨hq_im2, hq_pos, hq_neg⟩

/-- Refutation of the exact frozen `Row3GeometryR32` record on the R2 negative pin with
the canonical `joinSupport`. -/
theorem negativePinnedR2_geometry_empty :
    IsEmpty (Row3GeometryR32 negativeUnaryTower negativePinnedR2.smoothStage joinSupport) :=
  negativePort_attaching_obstruction negativePinnedR2.smoothStage negativePinnedR2_seamRead
    joinSupport negativeUnaryPort rfl (negativeMiddleAttachingSource_off_joinSupport negativeUnaryPort)

/-- Refutation of `JoinedCoreAttachingRegular` on the R2 negative pin. -/
theorem negativePinnedR2_not_joinedCoreAttachingRegular :
    ¬ JoinedCoreAttachingRegular negativePinnedR2.smoothStage negativeUnaryPort := by
  intro hReg
  let S := negativePinnedR2.smoothStage
  letI := S.charts
  letI := S.manifold
  let w : Vertex negativeUnaryTower 2 := (negativeUnaryTower.children 1).symm negativeUnaryPort
  have hw : negativeUnaryTower.children 1 w = negativeUnaryPort :=
    (negativeUnaryTower.children 1).apply_symm_apply negativeUnaryPort
  let z₀ := negativeMiddleAttachingSource negativeUnaryPort
  have hz₀_sph : z₀ ∈ sphere (0 : Plane)
      (FiniteKinkPorts.outerRadius (childCount negativeUnaryTower 1 negativeUnaryPort)) :=
    mem_sphere_zero_iff_norm.mpr (negativeMiddleAttachingSource_norm negativeUnaryPort)
  obtain ⟨hmd, hinj⟩ := hReg z₀ hz₀_sph
  obtain ⟨φ, q₀, hq₀_src, hq₀_im, hq₀_val, hread⟩ :=
    negativeMiddle_attaching_read S negativePinnedR2_seamRead w (by rw [hw]; rfl)
  rw [hw] at hq₀_val hread
  have hOff : z₀ ∉ joinSupport negativeUnaryPort :=
    negativeMiddleAttachingSource_off_joinSupport negativeUnaryPort
  have hfix : ∀ z, z ∉ joinSupport negativeUnaryPort →
      joinedCore negativeUnaryPort z = actualExtendedCore negativeUnaryTower negativeUnaryPort z :=
    fun z hz => joinTrack_fixed negativeUnaryPort 1 z hz
  have hφ_eq : φ q₀ = (joinedCore negativeUnaryPort z₀).val :=
    hq₀_val.trans (congrArg Subtype.val (hfix z₀ hOff).symm)
  let N : Plane → FourSpace := fun z => φ.symm (joinedCore negativeUnaryPort z).val
  have htgt : (joinedCore negativeUnaryPort z₀).val ∈ φ.toOpenPartialHomeomorph.target := by
    rw [← hφ_eq]
    exact φ.toOpenPartialHomeomorph.map_source hq₀_src
  have hφ_inv := φ.symm.isLocalDiffeomorphAt (𝓡∂ 4) 𝓘(ℝ, FourSpace) ∞ htgt
  have hN : ContDiffAt ℝ ∞ N z₀ :=
    contMDiffAt_iff_contDiffAt.mp (hφ_inv.contMDiffAt.comp z₀ hmd)
  have hiN : Function.Injective (fderiv ℝ N z₀) := by
    have h1 : Function.Injective
        (mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, FourSpace)
          ((fun y => φ.symm y) ∘ (fun w => (joinedCore negativeUnaryPort w).val)) z₀) := by
      rw [mfderiv_comp z₀ (hφ_inv.mdifferentiableAt (by simp)) (hmd.mdifferentiableAt (by simp))]
      exact (hφ_inv.isInvertible_mfderiv (by simp)).injective.comp hinj
    have h2 : Function.Injective (mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, FourSpace) N z₀) := h1
    rwa [mfderiv_eq_fderiv] at h2
  have hNz₀ : N z₀ = q₀ := by
    change φ.toOpenPartialHomeomorph.symm (joinedCore negativeUnaryPort z₀).val = q₀
    rw [← hφ_eq]
    exact φ.toOpenPartialHomeomorph.left_inv hq₀_src
  apply c2_halfplane_quadratic_obstruction N z₀ (c := 1 / 10) (C := 3 / 2)
    (by norm_num) (by norm_num) hN hiN (by rw [hNz₀]; exact hq₀_im)
  have hB_near : ∀ᶠ z in 𝓝 z₀, z ∉ joinSupport negativeUnaryPort :=
    (joinSupport_closed negativeUnaryPort).isOpen_compl.mem_nhds hOff
  filter_upwards [hB_near, hread] with z hzB ⟨q, hq_src, hq_val, hq_im2, hq_pos, hq_neg⟩
  have hNz : N z = q := by
    change φ.toOpenPartialHomeomorph.symm (joinedCore negativeUnaryPort z).val = q
    rw [hfix z hzB, ← hq_val]
    exact φ.toOpenPartialHomeomorph.left_inv hq_src
  rw [hNz]
  exact ⟨hq_im2, hq_pos, hq_neg⟩

end Poincare4D.A9Y
