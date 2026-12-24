import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step3_PreparedNeckWitness5D
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step3_SmoothDoubleTubeFamily5D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Candidate corrected prepared witness. Use the smooth-compatible double tube
family rather than the intrinsically inconsistent cap seam of the old one. -/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Outer

open Set Metric Topology Filter Function
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped NNReal Topology ContDiff Manifold BigOperators RealInnerProductSpace

structure Step3PreparedSmoothNeckWitness5D
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine}
    (orient : SmoothOrientation4D M)
    {δ_det : ControlRadius} {ι₁ ι₂ χ : Type}
    {belt : ι₁ → AnnularCInfFramedSphere M ∅}
    {att : ι₂ → AnnularCInfFramedSphere M ∅}
    {perm : ι₁ ≃ ι₂} {p : ι₁ → M}
    {pairX : χ → ι₁} {pairY : χ → ι₂}
    (C : SmoothOuterCollarSystem r (step3CollarRadius δ_det)
      ι₁ ι₂ χ belt att perm p pairX pairY)
    (S_big : AnnularSphereCollarDualSystem r (step3CollarRadius δ_det) (ι₁ ⊕ ι₂) χ) where
  I : Step3PreparedNeckInput5D orient C S_big
  F : SmoothDoubleTubedCliffordNeckFamily orient C I.discCInf I.L

theorem exists_annularGeomData_of_step2_collars_and_prepared_smooth_necks_4d
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} (hr : Continuous r)
    (hr_prop : Filter.Tendsto r (Filter.cocompact M) (Filter.cocompact HalfLine))
    (orient : SmoothOrientation4D M)
    {δ_det : ControlRadius} {ι₁ ι₂ χ : Type} [DecidableEq ι₂]
    {belt : ι₁ → AnnularCInfFramedSphere M ∅}
    {att : ι₂ → AnnularCInfFramedSphere M ∅}
    {perm : ι₁ ≃ ι₂} {p : ι₁ → M}
    (hp_in : ∀ x, p x ∈ Set.range (att (perm x)).core ∩ Set.range (belt x).core)
    {pairX : χ → ι₁} {pairY : χ → ι₂}
    (C : SmoothOuterCollarSystem r (step3CollarRadius δ_det)
      ι₁ ι₂ χ belt att perm p pairX pairY)
    (hφ_small_det : ∀ l : χ,
      HasControlDiameter r (chainControlRadius δ_det 4 (by omega))
        (C.φ l '' whitneyModelOuterThickOpen))
    (S_sys : AnnularSphereCollarDualSystem r δ_det (ι₁ ⊕ ι₂) χ)
    (hS_sph : S_sys.sph = SmoothOuterCollarSystem.sph belt att)
    (hS_colCore : ∀ l : χ, S_sys.colCore l = C.φ l '' whitneyModelOuterCollar)
    (S_big : AnnularSphereCollarDualSystem r (step3CollarRadius δ_det) (ι₁ ⊕ ι₂) χ)
    (hSbig_sph : S_big.sph = SmoothOuterCollarSystem.sph belt att)
    (hSbig_colCore : ∀ l : χ, S_big.colCore l = C.φ l '' whitneyModelBigCollar)
    (hfill_M : ∀ γ : C(BoundaryS1, M),
      ∃ G : C(ClosedD2, M),
        (∀ z : BoundaryS1, G (boundaryS1ToD2 z) = γ z) ∧
        ∀ u : ClosedD2, ∃ z : BoundaryS1,
          dist (r (G u)) (r (γ z)) <
            min (chainControlRadius δ_det 4 (by omega) (r (G u)))
              (chainControlRadius (step3CollarRadius δ_det) 4 (by omega) (r (G u))))
    (hSpin : ∀ k : χ, IsSpinCompatibleWhitneyCollar (C.φ k))
    (hWitness : Nonempty (Step3PreparedSmoothNeckWitness5D orient C S_big)) :
    ∃ G : BKKPR20Step34AnnularGeomData r δ_det ι₁ ι₂ χ,
      G.perm = perm ∧ G.p = p ∧ G.S_sys = S_sys := by
  classical
  have hfill_det : ∀ γ : C(BoundaryS1, M),
      ∃ G : C(ClosedD2, M),
        (∀ z : BoundaryS1, G (boundaryS1ToD2 z) = γ z) ∧
        ∀ u : ClosedD2, ∃ z : BoundaryS1,
          dist (r (G u)) (r (γ z)) <
            chainControlRadius δ_det 4 (by omega) (r (G u)) := fun γ => by
    obtain ⟨G, hb, hd⟩ := hfill_M γ
    exact ⟨G, hb, fun u => by obtain ⟨z, hz⟩ := hd u; exact ⟨z, lt_of_lt_of_le hz (min_le_left _ _)⟩⟩
  obtain ⟨W⟩ := hWitness
  let I := W.I
  obtain ⟨dualCInf, hdual_small, hdual_disj_bdy, hdual_bij, hlf, hdd_fin, hdd_tr,
      hdd_diag, hdd_off, hdu_du, hdu_self⟩ :=
    buildSmoothDoubleTubedCliffordDuals_4d orient C I.discCInf I.L I.H_L I.L_inj I.L_bij I.L_mid_KW
      I.L_disj_bdy I.L_pw I.L_disc_diag I.L_disc_off I.HL_bdy
      (fun γ => by obtain ⟨G, hb, _⟩ := hfill_M γ; exact ⟨G, hb⟩) W.F
  -- Step 4: Package `BKKPR20Step34AnnularGeomData r δ_det ι₁ ι₂ χ`!
  refine ⟨{
    continuous_r := hr
    proper_r := hr_prop
    orient := orient
    S_sys := S_sys
    hfill_M := hfill_det
    perm := perm
    p := p
    hp_in := fun x => by
      simpa only [hS_sph, SmoothOuterCollarSystem.sph, Sum.elim_inl, Sum.elim_inr] using hp_in x
    pairX := pairX
    pairY := pairY
    K_W := C.K_W
    b_int := C.b_int
    col := C.col
    K_W_eq := by
      unfold SmoothOuterCollarSystem.K_W AnnularSphereCollarDualSystem.ObsSph
      rw [hS_sph]
      congr 1
      refine Set.iUnion_congr fun k => ?_
      ext m; constructor
      · rintro ⟨x, hx, rfl⟩; exact ⟨⟨x, ⟨hx.1, hx.2.le⟩⟩, hx, rfl⟩
      · rintro ⟨z, hz, rfl⟩; exact ⟨z.1, hz, rfl⟩
    col_range_eq := fun k => (C.range_col_eq k).trans (hS_colCore k).symm
    col_disj_p := fun k => by rw [C.range_col_eq k]; exact C.φ_disj_p k
    col_A := fun k => by
      have h1 : Set.range (S_sys.sph (Sum.inr (pairY k))).core = Set.range (att (pairY k)).core := by
        rw [hS_sph]; rfl
      rw [h1, C.range_col_eq k, C.col_A k]
      ext m; constructor
      · rintro ⟨x, hx, rfl⟩; exact ⟨⟨x, whitneyModelSheetA_subset_outerCollar hx⟩, hx, rfl⟩
      · rintro ⟨z, hz, rfl⟩; exact ⟨z.1, hz, rfl⟩
    col_B := fun k => by
      have h1 : Set.range (S_sys.sph (Sum.inl (pairX k))).core = Set.range (belt (pairX k)).core := by
        rw [hS_sph]; rfl
      rw [h1, C.range_col_eq k, C.col_B k]
      ext m; constructor
      · rintro ⟨x, hx, rfl⟩; exact ⟨⟨x, whitneyModelSheetB_subset_outerCollar hx⟩, hx, rfl⟩
      · rintro ⟨z, hz, rfl⟩; exact ⟨z.1, hz, rfl⟩
    col_otherA := fun k y hy => by
      have h1 : Set.range (S_sys.sph (Sum.inr y)).core = Set.range (att y).core := by rw [hS_sph]; rfl
      rw [h1, C.range_col_eq k]
      exact (C.φ_otherA_thick k y hy).mono_right (Set.image_mono whitneyModelOuterCollar_subset_outerThickOpen')
    col_otherB := fun k x hx => by
      have h1 : Set.range (S_sys.sph (Sum.inl x)).core = Set.range (belt x).core := by rw [hS_sph]; rfl
      rw [h1, C.range_col_eq k]
      exact (C.φ_otherB_thick k x hx).mono_right (Set.image_mono whitneyModelOuterCollar_subset_outerThickOpen')
    excess_cover := fun x y m hm hnot => by
      have hm' : m ∈ Set.range (att y).core ∩ Set.range (belt x).core := by
        simpa only [hS_sph, SmoothOuterCollarSystem.sph, Sum.elim_inl, Sum.elim_inr] using hm
      obtain ⟨k, hkx, hky, hmk⟩ := C.excess_cover x y m hm' hnot
      exact ⟨k, hkx, hky, (C.range_col_eq k).symm ▸ hmk⟩
    discCInf := I.discCInf
    disc_small := I.disc_small
    disc_bijective_fderiv := I.disc_bij
    disc_dp_open := I.disc_dp_open
    disc_finite_dp := I.disc_fin_dp
    disc_disjoint_bdy_ne := fun k₁ k₂ hne => I.disc_disj_ne k₁ k₂ hne.symm
    disc_int_disjoint_bdy := I.disc_int_disj
    dualCInf := dualCInf
    dual_small := hdual_small
    dual_disjoint_bdy := hdual_disj_bdy
    dual_bijective_fderiv := hdual_bij
    locally_finite := hlf
    disc_dual_finite := hdd_fin
    disc_dual_trans := hdd_tr
    disc_dual_diag_sum := fun k => by
      obtain ⟨hfin', hsum'⟩ := hdd_diag k
      convert hsum' using 1
    disc_dual_off_sum := fun k₁ k₂ hne => by
      obtain ⟨hfin', hsum'⟩ := hdd_off k₁ k₂ hne
      convert hsum' using 1
    dual_dual_finite := fun k₁ k₂ hne => (hdu_du k₁ k₂ hne).choose
    dual_dual_trans := fun k₁ k₂ hne => (hdu_du k₁ k₂ hne).choose_spec.1
    dual_dual_sum := fun k₁ k₂ hne => (hdu_du k₁ k₂ hne).choose_spec.2
    dual_self_finite := fun k => (hdu_self k).choose
    dual_self_trans := fun k => (hdu_self k).choose_spec.1
    dual_self_sum := fun k => (hdu_self k).choose_spec.2
  }, rfl, rfl, rfl⟩
#print axioms buildSmoothDoubleTubedCliffordDuals_4d
#print axioms exists_annularGeomData_of_step2_collars_and_prepared_smooth_necks_4d

end Poincare4DModern.Outer
