import B7SectorPaste

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
open Set Topology
namespace Poincare4D.B7SectorSplice

open FiniteBranchingPlumbingTower (LevelTree)
open PlacementContractR3 (Stage rootMark)
open GlobalSelfPlumbing (Ambient normalRadius)
open SmoothStageLead SSRimCharts
open B7RimGerm (radialDepth rimPoint normalZeroSection)

variable {S Q : LevelTree} {n m : ℕ} {B' : StageBase S n} {B : StageBase Q m}
  {s' : SeamIndex S n} {s : SeamIndex Q m}
variable {P : Scale} {δ r η : ℝ}

theorem normal_on_seam {q : Ambient} (hσ : q.1.im = 0) (hρ : ‖q.2‖ ≤ δ) :
    normal P (forwardNormal δ q) = -((R P (δ - ‖q.2‖) : ℝ) : ℂ) := by
  let d := δ - ‖q.2‖
  have hd : 0 ≤ d := sub_nonneg.mpr hρ
  have hu : forwardNormal δ q = polar d (-(Real.pi / 4)) := by
    unfold forwardNormal rotateNormal
    rw [hσ]
    simp [polar,d]
  change normal P (forwardNormal δ q) = -((R P d : ℝ) : ℂ)
  rcases hd.eq_or_lt with h | h
  · rw [hu, ← h]
    simp [polar, normal_zero, R_zero]
  have ha : (polar d (-(Real.pi / 4))).arg = -(Real.pi / 4) := by
    simpa [argNear] using (polar_argNear h (θ := 0) (a := -(Real.pi / 4))
      (by rw [sub_zero]; exact abs_lt.mpr ⟨by linarith [Real.pi_pos],by linarith [Real.pi_pos]⟩))
  rw [normal, hu, norm_polar hd, angle, ha, neg_add_cancel, mul_zero]
  simp [polar,d]

theorem lift_on_seam {q : Ambient} (hσ : q.1.im = 0) (hρ : ‖q.2‖ ≤ δ) :
    lift P δ r q =
      ((q.1.re : ℂ), ((r - R P (δ - ‖q.2‖)) / ‖q.2‖) • q.2) := by
  unfold lift targetRadius
  rw [normal_on_seam hσ hρ]
  simp [sub_eq_add_neg]

theorem actual_marks (C' : SeamCollar B' s') (C : SeamCollar B s)
    (F : Fits P C' C r η) {q : Ambient} (hq : q ∈ tube C' η)
    (hσ : q.1.im = 0) (hρ : ‖q.2‖ ≤ s'.delta) :
    ∃ (a : FiniteKinkPorts.OuterTorus s'.count) (b : FiniteKinkPorts.OuterTorus s.count),
      a.1 = (FiniteOuterCoordinates.circleCoordinate s'.count).symm
        ((q.1.re : ℝ) : DifferentialGeometry.Topology.loopCircle) ∧
      b.1 = (FiniteOuterCoordinates.circleCoordinate s.count).symm
        ((q.1.re : ℝ) : DifferentialGeometry.Topology.loopCircle) ∧
      (a.2 : ℂ) = (normalRadius / s'.delta) • q.2 ∧
      (b.2 : ℂ) = (normalRadius / s.delta) •
        (((r - R P (s'.delta - ‖q.2‖)) / ‖q.2‖) • q.2) ∧
      C'.Γ q = s'.childMark a ∧ C'.Γ q = s'.parentMark a ∧
      formula C' C P r η (C'.Γ q) = s.childMark b ∧
      formula C' C P r η (C'.Γ q) = s.parentMark b := by
  obtain ⟨a,hap,han,ha⟩ := C'.seam q hq.1 hσ hρ
  have hdep : (lift P s'.delta r q).1.im = 0 := by
    rw [lift_on_seam hσ hρ]; exact Complex.ofReal_im _
  obtain ⟨b,hbp,hbn,hb⟩ := C.seam _ (lift_mem C' C F hq) hdep
    (fits_output C' C F hq).2.2.le
  rw [lift_phase] at hbp
  rw [lift_on_seam hσ hρ] at hbn
  rw [formula_rep C' C F hq]
  exact ⟨a,b,hap,hbp,han,hbn,ha,ha.trans (SSLeafCarrier.childMark_eq_parentMark S n s' a),
    hb,hb.trans (SSLeafCarrier.childMark_eq_parentMark Q m s b)⟩

private theorem source_depth (δ : ℝ) (q : Ambient) :
    q.1.im = -(‖forwardNormal δ q‖ * Real.sin (angle (forwardNormal δ q))) := by
  simpa only [rad_im, angle, Complex.neg_im, polar_im] using
    congrArg Complex.im (B7RimGerm.originalNormal_polar δ q)

private theorem source_radius (δ : ℝ) (q : Ambient) :
    ‖q.2‖ - δ = -(‖forwardNormal δ q‖ * Real.cos (angle (forwardNormal δ q))) := by
  simpa only [rad_re, angle, Complex.neg_re, polar_re] using
    congrArg Complex.re (B7RimGerm.originalNormal_polar δ q)

theorem lift_child_side (C' : SeamCollar B' s') {q : Ambient}
    (hq : q ∈ seamModel s'.delta C'.ε) (hσ : 0 < q.1.im) :
    0 < (lift P s'.delta r q).1.im := by
  have hu := forwardNormal_mem_sector C' hq
  have hne : forwardNormal s'.delta q ≠ 0 := fun h => hσ.ne' (SSRimBase.forwardNormal_eq_zero.mp h).2
  rw [lift_depth]
  apply child_depth P hu hne
  by_contra hn
  have hsin := Real.sin_nonneg_of_nonneg_of_le_pi (le_of_not_gt hn) (angle_bounds hu).2
  linarith [source_depth s'.delta q, mul_nonneg (norm_nonneg (forwardNormal s'.delta q)) hsin]

theorem lift_parent_side (C' : SeamCollar B' s') {q : Ambient}
    (hq : q ∈ parentPiece s'.delta C'.ε) :
    (lift P s'.delta r q).1.im ≤ 0 ∧
      ((lift P s'.delta r q).1.im = 0 ↔
        angle (forwardNormal s'.delta q) = Real.pi ∧ K P ‖forwardNormal s'.delta q‖ = 1) := by
  let u := forwardNormal s'.delta q
  have hu : u ∈ SSLeafPow.sector := forwardNormal_mem_sector C' hq.1
  have hne : u ≠ 0 := by
    intro h
    obtain ⟨hρ,hσ⟩ := SSRimBase.forwardNormal_eq_zero.mp h
    rcases hq.2 with h | h <;> linarith
  have hangle : 0 < angle u := by
    have hdepth := source_depth s'.delta q
    have hr := source_radius s'.delta q
    change q.1.im = -(‖u‖ * Real.sin (angle u)) at hdepth
    change ‖q.2‖ - s'.delta = -(‖u‖ * Real.cos (angle u)) at hr
    by_contra hn
    rcases (le_of_not_gt hn).lt_or_eq with hlt | he
    · have hsin := Real.sin_neg_of_neg_of_neg_pi_lt hlt
        (show -Real.pi < angle u by linarith [(angle_bounds hu).1, Real.pi_pos])
      have hs : 0 < q.1.im := by linarith [mul_neg_of_pos_of_neg (norm_pos_iff.mpr hne) hsin]
      rcases hq.2 with h | h
      · linarith
      · rcases hq.1.2.2 with h' | h' <;> linarith
    · rw [he,Real.sin_zero,mul_zero,neg_zero] at hdepth
      rw [he,Real.cos_zero,mul_one] at hr
      rcases hq.2 with h | h <;> linarith [norm_nonneg u]
  rw [lift_depth]
  exact parent_depth P hu hne hangle

theorem rim_normal_zero (C' : SeamCollar B' s') (τ θ : ℝ) :
    forwardNormal s'.delta (rimPoint s'.delta τ θ) = 0 := by
  apply SSRimBase.forwardNormal_eq_zero.mpr
  exact ⟨norm_polar (lt_trans C'.ε_pos C'.ε_lt).le θ,Complex.ofReal_im τ⟩

theorem rim_in_tube (C' : SeamCollar B' s') (hη : 0 < η) (τ θ : ℝ) :
    rimPoint s'.delta τ θ ∈ tube C' η := by
  refine ⟨(B7RimGerm.rimPoint_mem C' τ θ).1.1,?_⟩
  change ‖forwardNormal s'.delta (rimPoint s'.delta τ θ)‖ < η
  simpa [rim_normal_zero C' τ θ] using hη

theorem rim_lift (C' : SeamCollar B' s') (τ θ : ℝ) :
    lift P s'.delta r (rimPoint s'.delta τ θ) = rimPoint r τ θ := by
  have hδ := C'.ε_pos.trans C'.ε_lt
  apply Prod.ext
  · apply Complex.ext
    · rw [lift_phase]
      rfl
    · rw [lift_depth, rim_normal_zero C' τ θ, normal_zero]
      rfl
  · change (targetRadius P s'.delta r (rimPoint s'.delta τ θ) / ‖polar s'.delta θ‖) •
      polar s'.delta θ = polar r θ
    rw [norm_polar hδ.le]
    have he : targetRadius P s'.delta r (rimPoint s'.delta τ θ) = r := by
      simp [targetRadius, rim_normal_zero C' τ θ, normal_zero]
    rw [he]
    change (r / s'.delta) • (s'.delta • (Circle.exp θ : ℂ)) = r • (Circle.exp θ : ℂ)
    rw [smul_smul, div_mul_cancel₀ _ hδ.ne']

theorem formula_rim (C' : SeamCollar B' s') (C : SeamCollar B s)
    (F : Fits P C' C r η) (τ θ : ℝ) :
    formula C' C P r η (C'.Γ (rimPoint s'.delta τ θ)) = C.Γ (rimPoint r τ θ) := by
  rw [formula_rep C' C F (rim_in_tube C' (P.a_pos.trans (P.a_lt_b.trans F.b_lt)) τ θ),rim_lift C' τ θ]

/-- Removing the two closed negative marks leaves an open full-rim domain. -/
def relativeDomain (C' : SeamCollar B' s') (C : SeamCollar B s) (P : Scale) (r η : ℝ) :
    Set (Stage S n) :=
  (domain C' η ∩ formula C' C P r η ⁻¹' (range (rootMark Q m))ᶜ) ∩ (range (rootMark S n))ᶜ

theorem relativeDomain_open (C' : SeamCollar B' s') (C : SeamCollar B s) (F : Fits P C' C r η) :
    IsOpen (relativeDomain C' C P r η) :=
  ((formula_continuousOn C' C F).isOpen_inter_preimage (domain_open C' η)
    (isCompact_range (rootMark Q m).continuous).isClosed.isOpen_compl).inter
      (isCompact_range (rootMark S n).continuous).isClosed.isOpen_compl

theorem relativeDomain_contains_rim (C' : SeamCollar B' s') (C : SeamCollar B s)
    (F : Fits P C' C r η) (hs' : s'.d = 0) (hs : s.d = 0) (τ θ : ℝ) :
    C'.Γ (rimPoint s'.delta τ θ) ∈ relativeDomain C' C P r η := by
  have hη := P.a_pos.trans (P.a_lt_b.trans F.b_lt)
  have hpos := mul_pos P.lam_pos hη
  have hr : 0 < r := hpos.trans F.radius_pos
  have hrd : r < s.delta := by linarith [F.radius_lt]
  have h := B7FullRim.relativeDomain_contains_rim C' C hs' hs τ θ r P.c hr hrd P.c_pos.ne'
  have ht := rim_in_tube C' hη τ θ
  refine ⟨⟨⟨_,ht,rfl⟩,?_⟩,h.2⟩
  have he := B7FullRim.fullMap_center C' C τ θ r P.c hr hrd P.c_pos.ne'
  change B7FullRim.fullFormula C' C r P.c (C'.Γ (rimPoint s'.delta τ θ)) = _ at he
  change formula C' C P r η (C'.Γ (rimPoint s'.delta τ θ)) ∉ range (rootMark Q m)
  rw [formula_rim C' C F τ θ, ← he]
  exact h.1.2

theorem relativeDomain_avoids_sections (C' : SeamCollar B' s') (C : SeamCollar B s)
    (F : Fits P C' C r η) {x : Stage S n} (hx : x ∈ relativeDomain C' C P r η) :
    x ∉ range (rootMark S n) ∧ x ∉ normalZeroSection C' ∧
    formula C' C P r η x ∉ range (rootMark Q m) ∧
    formula C' C P r η x ∉ normalZeroSection C := by
  obtain ⟨q,hq,he⟩ := hx.1.1
  refine ⟨hx.2,?_,hx.1.2,?_⟩
  · rintro ⟨p,hp,hp'⟩
    have hz := (C'.inj q hq.1 p hp.1 (he.trans hp'.symm)).1
    exact (norm_pos_iff.mp (tube_source_pos C' C F hq)) (hz.symm.trans hp.2)
  · rw [← he,formula_rep C' C F hq]
    rintro ⟨p,hp,hp'⟩
    have hz := (C.inj _ (lift_mem C' C F hq) p hp.1 hp'.symm).1
    have hp0 := (fits_output C' C F hq).1
    have hn : 0 < ‖(lift P s'.delta r q).2‖ := by
      rw [lift_norm (tube_source_pos C' C F hq) hp0]
      exact hp0
    exact (norm_pos_iff.mp hn) (hz.symm.trans hp.2)

end Poincare4D.B7SectorSplice
