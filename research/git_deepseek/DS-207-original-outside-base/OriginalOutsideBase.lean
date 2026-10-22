import OriginalOutsideBaseTarget

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open Set Function Metric Topology
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualOriginalOutsideBase
open CoreReembedding.WhitneyGeneralPosition ManifoldRelativeImmersion
open ActualGlobalPlumbingCompatibility ActualPlumbingCutPresentation
open OriginalRawGenericWhitneyFilling ActualLocalSignedQuotient

/-- The actual outside-base transport: every original open room is exactly the
corresponding standard open room, and the same supplied full-room
homeomorphism `h` restricts to the outside base with the exact forward
formula. -/
theorem actualOutsideBaseTarget_holds : actualOutsideBaseTarget := by
  intro X _ _ _ _ d S P G n κ a ha h hf
  have hA_pos : (0 : ℝ) < GlobalSelfPlumbing.portRadius := by
    norm_num [GlobalSelfPlumbing.portRadius]
  have ha_pos : (0 : ℝ) < a := ha.positive
  have ha_ne : a ≠ 0 := ne_of_gt ha_pos
  have hA_ne : GlobalSelfPlumbing.portRadius ≠ 0 := ne_of_gt hA_pos
  have hroom : ∀ (z : S) (i : P.representatives) (side : Bool),
      dist (h z).val (FiniteKinkPorts.center (κ i, side)) <
          GlobalSelfPlumbing.portRadius ↔
        dist z.val (center (i, side)) < a := by
    intro z i side
    constructor
    · intro hzt
      let v : ℂ := (h z).val - FiniteKinkPorts.center (κ i, side)
      let u : ℂ := (a / GlobalSelfPlumbing.portRadius : ℝ) • star v
      have hstar_u : star u = (a / GlobalSelfPlumbing.portRadius : ℝ) • v := by
        change star ((a / GlobalSelfPlumbing.portRadius : ℝ) • star v) = _
        rw [star_smul, star_trivial, star_star]
      have hu_lt : ‖u‖ < a := by
        have hv : ‖v‖ = dist (h z).val (FiniteKinkPorts.center (κ i, side)) := by
          dsimp [v]
          rw [dist_eq_norm]
        calc
          ‖u‖ = ‖(a / GlobalSelfPlumbing.portRadius : ℝ) • star v‖ := rfl
          _ = ‖(a / GlobalSelfPlumbing.portRadius : ℝ)‖ * ‖star v‖ := norm_smul _ _
          _ = (a / GlobalSelfPlumbing.portRadius) * ‖v‖ := by
                rw [Real.norm_of_nonneg (div_pos ha_pos hA_pos).le]
                rw [show ‖star v‖ = ‖v‖ by simp [RCLike.star_def]]
          _ = (a / GlobalSelfPlumbing.portRadius) *
                dist (h z).val (FiniteKinkPorts.center (κ i, side)) := by rw [hv]
          _ < (a / GlobalSelfPlumbing.portRadius) * GlobalSelfPlumbing.portRadius :=
                mul_lt_mul_of_pos_left hzt (div_pos ha_pos hA_pos)
          _ = a := by field_simp [hA_ne]
      have hform := hf i side u hu_lt.le
      have hclose :
          (h ⟨center (i, side) + u, interior_subset (source_interior_radius G ha (i, side)
            (by simpa [Metric.mem_closedBall, dist_eq_norm] using hu_lt.le))⟩).val =
            (h z).val := by
        rw [hform]
        rw [hstar_u]
        rw [smul_smul]
        have hcoef : (GlobalSelfPlumbing.portRadius / a) *
            (a / GlobalSelfPlumbing.portRadius) = 1 := by
          field_simp [ha_ne, hA_ne]
        rw [hcoef, one_smul]
        dsimp [v]
        abel
      have hsub :
          (⟨center (i, side) + u, interior_subset (source_interior_radius G ha (i, side)
            (by simpa [Metric.mem_closedBall, dist_eq_norm] using hu_lt.le))⟩ : S) = z :=
        h.injective (Subtype.ext hclose)
      have hzval : z.val = center (i, side) + u :=
        (congrArg Subtype.val hsub).symm
      have hdist : dist z.val (center (i, side)) = ‖u‖ := by
        rw [hzval, dist_eq_norm]
        congr 1
        abel
      rwa [hdist]
    · intro hzt
      let u : ℂ := z.val - center (i, side)
      have hu_lt : ‖u‖ < a := by
        have hnorm : ‖u‖ = dist z.val (center (i, side)) := by
          dsimp [u]
          rw [dist_eq_norm]
        rw [hnorm]
        exact hzt
      have hform := hf i side u hu_lt.le
      have hz_eq :
          (⟨center (i, side) + u, interior_subset (source_interior_radius G ha (i, side)
            (by simpa [Metric.mem_closedBall, dist_eq_norm] using hu_lt.le))⟩ : S) = z := by
        apply Subtype.ext
        dsimp [u]
        abel
      have hval : (h z).val = FiniteKinkPorts.center (κ i, side) +
          (GlobalSelfPlumbing.portRadius / a) • star u := by
        rw [← hz_eq]
        exact hform
      have hdist : dist (h z).val (FiniteKinkPorts.center (κ i, side)) =
          ‖(GlobalSelfPlumbing.portRadius / a) • star u‖ := by
        rw [hval, dist_eq_norm]
        congr 1
        abel
      rw [hdist, norm_smul]
      rw [Real.norm_of_nonneg (div_pos hA_pos ha_pos).le]
      rw [show ‖star u‖ = ‖u‖ by simp [RCLike.star_def]]
      calc
        (GlobalSelfPlumbing.portRadius / a) * ‖u‖ <
            (GlobalSelfPlumbing.portRadius / a) * a :=
          mul_lt_mul_of_pos_left hu_lt (div_pos hA_pos ha_pos)
        _ = GlobalSelfPlumbing.portRadius := by field_simp [ha_ne]
  constructor
  · exact hroom
  · have hf_mem : ∀ z : OutsideBase G a,
        (h z.val).val ∈ FiniteKinkPorts.outsideBase n := by
      intro z
      refine ⟨(h z.val).property, ?_⟩
      intro hmem
      obtain ⟨l, hl⟩ := Set.mem_iUnion.mp hmem
      rcases l with ⟨j, side⟩
      let i : P.representatives := κ.symm j
      have hκ : κ i = j := κ.apply_symm_apply j
      have hlt : dist (h z.val).val (FiniteKinkPorts.center (κ i, side)) <
          GlobalSelfPlumbing.portRadius := by
        simpa [Metric.mem_ball, hκ] using hl
      have hsrc : dist (z.val : ℂ) (center (i, side)) < a :=
        (hroom z.val i side).mp hlt
      have hge : a ≤ dist (z.val : ℂ) (center (i, side)) := z.property (i, side)
      linarith
    have hg_mem : ∀ w : FiniteKinkPorts.Base n,
        h.symm ⟨w.val, w.property.1⟩ ∈ OutsideBase G a := by
      intro w l
      rcases l with ⟨i, side⟩
      have hh : (h (h.symm ⟨w.val, w.property.1⟩)).val = w.val := by simp
      have hnot : ¬ dist (h (h.symm ⟨w.val, w.property.1⟩)).val
          (FiniteKinkPorts.center (κ i, side)) < GlobalSelfPlumbing.portRadius := by
        rw [hh]
        intro hlt
        exact w.property.2 (Set.mem_iUnion.mpr ⟨(κ i, side), by
          simpa [Metric.mem_ball] using hlt⟩)
      have hnotsrc : ¬ dist (h.symm ⟨w.val, w.property.1⟩).val
          (center (i, side)) < a := by
        intro hlt
        exact hnot ((hroom (h.symm ⟨w.val, w.property.1⟩) i side).mpr hlt)
      exact le_of_not_gt hnotsrc
    let f : OutsideBase G a → FiniteKinkPorts.Base n := fun z =>
      ⟨(h z.val).val, hf_mem z⟩
    let g : FiniteKinkPorts.Base n → OutsideBase G a := fun w =>
      ⟨h.symm ⟨w.val, w.property.1⟩, hg_mem w⟩
    have hleft : Function.LeftInverse g f := by
      intro z
      apply Subtype.ext
      show (h.symm ⟨(f z).val, (f z).property.1⟩ : S) = z.val
      have hfz : (⟨(f z).val, (f z).property.1⟩ :
          ↥(Metric.closedBall (0 : ℂ) (FiniteKinkPorts.outerRadius n))) = h z.val :=
        Subtype.ext rfl
      rw [hfz, Homeomorph.symm_apply_apply]
    have hright : Function.RightInverse g f := by
      intro w
      apply Subtype.ext
      show (h (h.symm ⟨w.val, w.property.1⟩)).val = w.val
      rw [Homeomorph.apply_symm_apply]
    let e : OutsideBase G a ≃ FiniteKinkPorts.Base n :=
      { toFun := f
        invFun := g
        left_inv := hleft
        right_inv := hright }
    have hf_cont : Continuous f := by
      dsimp [f]
      exact (continuous_subtype_val.comp
        (h.continuous.comp continuous_subtype_val)).subtype_mk (fun z => hf_mem z)
    have hg_cont : Continuous g := by
      dsimp [g]
      have h1 : Continuous (fun w : FiniteKinkPorts.Base n =>
          (⟨w.val, w.property.1⟩ :
            ↥(Metric.closedBall (0 : ℂ) (FiniteKinkPorts.outerRadius n)))) :=
        continuous_subtype_val.subtype_mk (fun w => w.property.1)
      exact (h.symm.continuous.comp h1).subtype_mk (fun w => hg_mem w)
    refine ⟨{ toEquiv := e
              continuous_toFun := hf_cont
              continuous_invFun := hg_cont }, ?_⟩
    intro z
    rfl

end Poincare4D.ActualOriginalOutsideBase
