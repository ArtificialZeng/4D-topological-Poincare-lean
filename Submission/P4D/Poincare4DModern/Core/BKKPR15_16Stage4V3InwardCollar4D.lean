import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4PreparedTorusReduction4D
import Submission.P4D.Poincare4DModern.Core.TwoScaleProp16InterfaceV3_4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! The pointwise common inward-collar correspondence follows from the
actual disk-moving normalization used in constructing the model stage.
It is inverse normalization, not merely set inclusion. -/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

section Generic

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M]
  [IsManifold (𝓘(ℝ,Euc4)) ∞ M] {K K' : Set M}
  {b : FramedDiskBoundary M K} {b' : FramedDiskBoundary M K'}

/-- Exact inverse of the disk-moving normalization in the actual first
stage. Central punctures avoid the entire closed inward annulus; the
normalization is smooth in both directions and fixes the attaching circle.
This result applies to a selected tubing with pointwise inward match before
normalization, not an arbitrary tubing preserving only a set. -/
theorem Stage1PuncturedTubing.exists_diskReparam_inwardMatch
    (C : OuterWhitneyCollar4D b b')
    (T : Stage1PuncturedTubing b (C.collarMap '' outerCollarInnerOpen))
    (hhalf : ∀ j, ‖T.u j‖ + T.δ j < 1/2)
    (hmatch : ∀ (p : outerCollarAnnulus), ‖(p.1.1:Euc 2)‖ ≤ 1/2 →
      C.collarMap p = T.F (euc2ProdToEuc4 ((2:ℝ) • p.1.1.1,p.1.2.1))) :
    ∃ e : Euc2 ≃ₜ Euc2,
      ContDiff ℝ ∞ (e : Euc2 → Euc2) ∧
      ContDiff ℝ ∞ (e.symm : Euc2 → Euc2) ∧
      e '' ClosedD2 = ClosedD2 ∧
      (∀ z ∈ BoundaryS1, e z = z) ∧
      (∀ (p : outerCollarAnnulus), ‖(p.1.1:Euc 2)‖ ≤ 1/2 →
        C.collarMap p = T.stage.baseMap
          (euc2ProdToEuc4 (e ((2:ℝ) • p.1.1.1),p.1.2.1))) ∧
      (∀ (p : outerCollarAnnulus), ‖(p.1.1:Euc 2)‖ ≤ 1/2 →
        ∀ j : Fin T.stage.toThickened.genus,
          punctureRadius T.stage.toThickened.genus <
            ‖e ((2:ℝ) • p.1.1.1) - punctureCenter T.stage.toThickened.genus j‖) := by
  classical
  let g := T.g
  let u := T.u
  let δ := T.δ
  have hg : 1 ≤ g := T.hg
  have hδ0 : ∀ j, 0 < δ j := T.hδ0
  have hu_in : ∀ j, ‖u j‖ + δ j < 1 := T.hu_in
  have hu_disj : Pairwise fun j₁ j₂ => δ j₁ + δ j₂ < ‖u j₁ - u j₂‖ := T.hu_disj
  let gaps : Finset ℝ := insert (1 / 2 : ℝ) (Finset.univ.image fun j : Fin g => 1 - (‖u j‖ + δ j))
  have hgne : gaps.Nonempty := Finset.insert_nonempty _ _
  let η : ℝ := (gaps.min' hgne) / 2
  have hη_pos : 0 < η := by
    dsimp only [η]; apply half_pos; rw [Finset.lt_min'_iff]
    intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx'
    · norm_num
    · rcases Finset.mem_image.mp hx' with ⟨j, -, rfl⟩; linarith [hu_in j]
  have hη_le_quarter : η ≤ 1 / 4 := by
    have hle : gaps.min' hgne ≤ 1 / 2 := Finset.min'_le gaps _ (Finset.mem_insert_self _ _)
    dsimp only [η]; linarith
  have hu_in_η : ∀ j, ‖u j‖ + δ j < 1 - η := fun j => by
    have hle : gaps.min' hgne ≤ 1 - (‖u j‖ + δ j) :=
      Finset.min'_le gaps _ (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩))
    have hpos_m : 0 < gaps.min' hgne := by dsimp only [η] at hη_pos; linarith
    dsimp only [η]; linarith
  have hv_in_η : ∀ j : Fin g, ‖punctureCenter g j‖ + punctureRadius g < 1 - η := fun j => by
    linarith [punctureCenter_norm_add_radius_lt_quarter hg j, hη_le_quarter]
  have hv_disj : Pairwise fun j₁ j₂ : Fin g =>
      punctureRadius g + punctureRadius g < ‖punctureCenter g j₁ - punctureCenter g j₂‖ := fun j₁ j₂ hne => by
    have hsep := punctureCenter_sep hg hne
    have hrad : punctureRadius g = 1 / (16 * (g : ℝ)) := rfl
    have hpos : (0 : ℝ) < 1 / (16 * (g : ℝ)) := by positivity
    rw [hrad] at hsep ⊢; linarith
  have hψ_ex := exists_2d_disc_moving_diffeo hη_pos (by linarith)
    u (punctureCenter g) δ (fun _ => punctureRadius g) hδ0 (fun _ => punctureRadius_pos hg)
    hu_in_η hv_in_η hu_disj hv_disj
  let ψ : SmoothEucDiffeo 2 := hψ_ex.choose
  have hψ_fix := hψ_ex.choose_spec.1
  have hψ_map := hψ_ex.choose_spec.2
  let lift : Euc4 → Euc4 := fun z =>
    euc2ProdToEuc4 (ψ.toEquiv (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2)
  have hBase : T.stage.baseMap = T.F ∘ lift := rfl
  have hUnit (x : Euc2) : ‖ψ.toEquiv x‖ ≤ 1 ↔ ‖x‖ ≤ 1 := by
    constructor
    · intro hx
      by_contra! h
      have heq := hψ_fix x (by linarith)
      rw [heq] at hx
      linarith
    · intro hx
      by_contra! h
      have heq := ψ.toEquiv.injective (hψ_fix (ψ.toEquiv x) (by linarith))
      rw [heq] at h
      linarith
  have hOutside (j : Fin g) (x : Euc2) :
      punctureRadius g < ‖x - punctureCenter g j‖ ↔ δ j < ‖ψ.toEquiv x - u j‖ := by
    have hScale {r : ℝ} (hr : 0 < r) (c z : Euc2) (h : ‖z - c‖ ≤ r) :
        ∃ w : Euc2, ‖w‖ ≤ 1 ∧ c + r • w = z := by
      refine ⟨r⁻¹ • (z - c), ?_, ?_⟩
      · rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hr, inv_mul_eq_div, div_le_one hr]
        exact h
      · rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul, add_sub_cancel]
    have hPos := punctureRadius_pos hg
    constructor
    · intro hx
      by_contra! h
      obtain ⟨w, hw, heq⟩ := hScale (hδ0 j) (u j) (ψ.toEquiv x) h
      have hxEq := ψ.toEquiv.injective ((hψ_map j w hw).trans heq)
      rw [← hxEq, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hPos] at hx
      nlinarith
    · intro hx
      by_contra! h
      obtain ⟨w, hw, heq⟩ := hScale hPos (punctureCenter g j) x h
      rw [← heq, hψ_map j w hw, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_pos (hδ0 j)] at hx
      nlinarith [hδ0 j]
  let e : Euc2 ≃ₜ Euc2 :=
    { toEquiv := ψ.toEquiv.symm
      continuous_toFun := ψ.contDiff_invFun.continuous
      continuous_invFun := ψ.contDiff_toFun.continuous }
  have he (x : Euc2) : ψ.toEquiv (e x) = x := ψ.toEquiv.apply_symm_apply x
  refine ⟨e,ψ.contDiff_invFun,ψ.contDiff_toFun,?_,?_,?_,?_⟩
  · ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      rw [mem_closedBall_zero_iff] at hy ⊢
      exact (hUnit (e y)).mp (by rw [he]; exact hy)
    · intro hx
      refine ⟨ψ.toEquiv x, mem_closedBall_zero_iff.mpr
        ((hUnit x).mpr (mem_closedBall_zero_iff.mp hx)), ?_⟩
      exact ψ.toEquiv.symm_apply_apply x
  · intro z hz
    apply ψ.toEquiv.injective
    rw [he,hψ_fix z (by rw [mem_sphere_zero_iff_norm.mp hz]; linarith)]
  · intro p hp
    rw [hmatch p hp,hBase]
    simp only [Function.comp_apply,lift,euc4ToEuc2Prod_euc2ProdToEuc4,he]
  · intro p hp j
    change punctureRadius g < ‖e ((2:ℝ) • p.1.1.1) - punctureCenter g j‖
    apply (hOutside j _).mpr
    rw [he]
    have htri : ‖(2:ℝ) • p.1.1.1‖ ≤ ‖(2:ℝ) • p.1.1.1 - u j‖ + ‖u j‖ := by
      simpa using norm_add_le ((2:ℝ) • p.1.1.1 - u j) (u j)
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)] at htri
    have hn : (1/4:ℝ) ≤ ‖(p.1.1:Euc 2)‖ := p.2
    linarith [hhalf j]

end Generic

section Selected

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aGeometricRadius η_fill) K ι}

/-- The explicit Stage4 base thinning fixes the *closed* inward annulus,
including its inner end and full normal disk. This is the pre-normalized
pointwise compatibility needed by V3, stronger than preserves. -/
theorem P1ABaseFamily.closed_inward_match
    {Q : P1APreparedStage3Output η_fill P} {k : Q.S.κ}
    {C : P1APunctureChoice Q k} {δ : C.Sizes} {a : ℝ}
    (B : P1ABaseFamily C δ a) (ρ : B.Thinning) (ha : a < 1/2)
    (p : outerCollarAnnulus) (hp : ‖(p.1.1:Euc 2)‖ ≤ 1/2) :
    (Q.S.outerCollar k).collarMap p = B.F ρ
      (euc2ProdToEuc4 ((2:ℝ) • p.1.1.1,p.1.2.1)) := by
  let q := preparedInnerHandle p hp
  have hq : (1/2:ℝ) ≤ ‖(q.1:Euc 2)‖ := by
    change (1/2:ℝ) ≤ ‖(2:ℝ) • (p.1.1:Euc 2)‖
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    have hpmin : (1/4:ℝ) ≤ ‖(p.1.1:Euc 2)‖ := p.2
    linarith
  have ht : preparedThinMap ρ.1 a (handleToEuc4 q) = handleToEuc4 q := by
    have hscale : (1+2*a)/2 ≤
      ‖(euc4ToEuc2Prod (affDisc4D 0 2 (handleToEuc4 q))).1‖ := by
      simp only [affDisc4D,handleToEuc4,euc4ToEuc2Prod_euc2ProdToEuc4,
        zero_add,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
      linarith
    unfold preparedThinMap
    simp only [Function.comp_apply]
    rw [thinNormalMap4D_eq_id_of_ge (by linarith : 2*a < 1) hscale,
      affDisc4D_leftInv 0 (by norm_num : (2:ℝ) ≠ 0)]
  change (Q.S.outerCollar k).collarMap p =
    (Q.S.whitney k).extMap (preparedThinMap ρ.1 a (handleToEuc4 q))
  rw [ht,(Q.S.whitney k).extMap_eq]
  exact Q.inner_match k p hp

/-- Apply the exact inverse-normalization collar theorem to the actual
selected root and its final height-two grope, with the stage-two
attachments playing no role in the normalization. -/
theorem P1ATorusChartPieces.exists_final_inwardMatch
    {Q : P1APreparedStage3Output η_fill P} {k : Q.S.κ}
    {C : P1APunctureChoice Q k} {δ : C.Sizes} {a : ℝ}
    (B : P1ABaseFamily C δ a) (ρ : B.Thinning) (ha : a < 1/2)
    (t : P1ATorusChartPieces C δ (B.F ρ))
    (A : Stage2BasisAttachments (P1ATorusChartPieces.tubing B ρ t).stage) :
    let G := A.grope.toSmoothModelHeight2Grope4D A.finiteTopCapDoublePoints
    ∃ e : Euc2 ≃ₜ Euc2,
      ContDiff ℝ ∞ (e : Euc2 → Euc2) ∧
      ContDiff ℝ ∞ (e.symm : Euc2 → Euc2) ∧
      e '' ClosedD2 = ClosedD2 ∧
      (∀ z ∈ BoundaryS1, e z = z) ∧
      (∀ (p : outerCollarAnnulus), ‖(p.1.1:Euc 2)‖ ≤ 1/2 →
        (Q.toOG.outerCollar k).collarMap p = G.stage1.baseMap
          (euc2ProdToEuc4 (e ((2:ℝ) • p.1.1.1),p.1.2.1))) ∧
      (∀ (p : outerCollarAnnulus), ‖(p.1.1:Euc 2)‖ ≤ 1/2 →
        ∀ j : Fin G.stage1.toThickened.genus,
          punctureRadius G.stage1.toThickened.genus <
            ‖e ((2:ℝ) • p.1.1.1) - punctureCenter G.stage1.toThickened.genus j‖) :=
  (P1ATorusChartPieces.tubing B ρ t).exists_diskReparam_inwardMatch
    (Q.toOG.outerCollar k) (C.size_half δ) (B.closed_inward_match ρ ha)

end Selected

#print axioms Stage1PuncturedTubing.exists_diskReparam_inwardMatch
#print axioms P1ABaseFamily.closed_inward_match
#print axioms P1ATorusChartPieces.exists_final_inwardMatch

end Poincare4DModern.Core
