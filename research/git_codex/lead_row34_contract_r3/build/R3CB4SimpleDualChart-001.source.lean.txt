import R3CB4LocalBase


noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
open Set Metric Topology
open scoped ContinuousMap ContDiff
namespace Poincare4D.Row34R3
open FiniteBranchingPlumbingTower (LevelTree PortIndex)
open Thm51Rows34
open Thm51Rows34.R2 (Plane FourSpace sheetCoordinates intersectionDerivative)

/-- Simple-point product chart (`Z₁ = ∅, Z₂ = {0}`). -/
theorem simplePoint_chart {Q : LevelTree} {E : Row3Geometry Q} (M : MovedCores E)
    (a : PortIndex Q 1) {z₀ : Plane}
    (hz₀ : z₀ ∉ doublePoints M a) (U : Set (Complement Q)) (hU : IsOpen U)
    (hxU : M.core a z₀ ∈ U) :
    ∃ C : ProductChart M, C.Z₁ = ∅ ∧ C.Z₂ = {0} ∧
      C.Φ ⟨(0, 0), mem_ball_self C.hr₁, mem_ball_self C.hr₂⟩ = M.core a z₀ ∧
      range C.Φ ⊆ U ∧
      ∀ u (hu : u ∈ ball (0 : Plane) C.r₁),
        ∃ z ∉ doublePoints M a, C.Φ ⟨(u, 0), hu, mem_ball_self C.hr₂⟩ = M.core a z := by
  let x₀ := M.core a z₀
  let φs := (M.immersion a).source.chart z₀
  let w₀ := φs z₀
  have hzreg : z₀ ∈ (M.immersion a).source.regular := by rw [M.regular a]; trivial
  have hzs : z₀ ∈ φs.source := (M.immersion a).source.mem_source z₀ hzreg
  let c := E.charts.chart x₀.val.val
  have hxs : x₀.val.val ∈ c.source := E.charts.mem_source _ ((M.immersion a).image_regular z₀ hzreg)
  let g := sheetCoordinates (coreAmbient E) (M.immersion a).source (M.core a) z₀ x₀
  have hcd_g : ContDiffAt ℝ ∞ g w₀ := (M.immersion a).smooth z₀ hzreg
  obtain ⟨N, eL, heL⟩ := exists_compl_equiv (fderiv ℝ g w₀) ((M.immersion a).rank_two z₀ hzreg)
  let F : FourSpace → FourSpace := fun p => g (w₀ + p.1) + N (0 + p.2) - 0
  have hcd_N : ContDiffAt ℝ ∞ (fun v : Plane => N v) 0 := N.contDiff.contDiffAt
  have hF_df := hasFDerivAt_sheetSum (y₀ := (0 : FourSpace)) hcd_g hcd_N
  have hf_F : HasFDerivAt F (eL : FourSpace →L[ℝ] FourSpace) (0, 0) := by
    have hN0 : fderiv ℝ (fun v : Plane => N v) 0 = N := N.hasFDerivAt.fderiv
    have heq : (fderiv ℝ g w₀).coprod (fderiv ℝ (fun v : Plane => N v) 0) =
        (eL : FourSpace →L[ℝ] FourSpace) := by rw [hN0, heL]
    exact heq ▸ hF_df.2
  have hF0 : F (0, 0) = c x₀.val.val := by
    simp only [F, add_zero, map_zero, sub_zero, g, sheetCoordinates, Function.comp_apply]
    change c (M.core a (φs.symm (φs z₀))).val.val = _
    rw [φs.left_inv hzs]
  obtain ⟨r, hr, Φ₀, hΦ₀_emb, hΦ₀_U, hΦ₀_val⟩ := lift_ift_to_complement x₀ (M.off_boundary a z₀)
    ((M.immersion a).image_regular z₀ hzreg) F eL hF_df.1 hf_F hF0
    (U ∩ (otherCores M a)ᶜ) (hU.inter (isClosed_otherCores M a).isOpen_compl)
    ⟨hxU, core_not_mem_otherCores M a z₀⟩
  have hsrc_open : IsOpen (φs.target ∩ φs.symm ⁻¹' ((doublePoints M a)ᶜ ∩
      (fun z => (M.core a z).val.val) ⁻¹' c.source)) :=
    φs.symm.continuousOn.isOpen_inter_preimage φs.open_target
      ((finite_doublePoints M a).isClosed.isOpen_compl.inter
        (c.open_source.preimage ((continuous_subtype_val.comp continuous_subtype_val).comp (M.core a).continuous)))
  obtain ⟨r_s, hr_s, hball_s⟩ := Metric.isOpen_iff.mp hsrc_open w₀
    ⟨φs.map_source hzs, by rw [mem_preimage, φs.left_inv hzs]; exact ⟨hz₀, hxs⟩⟩
  let r₀ := min r r_s
  have hr₀ : 0 < r₀ := lt_min hr hr_s
  have hV_open : IsOpen (φs.symm '' ball w₀ r₀) :=
    (φs.symm.isOpen_image_iff_of_subset_source
      ((Metric.ball_subset_ball (min_le_right _ _)).trans (hball_s.trans inter_subset_left))).mpr isOpen_ball
  have hK_cl : IsClosed (M.core a '' (φs.symm '' ball w₀ r₀)ᶜ) :=
    (M.core_proper a).isClosedMap _ hV_open.isClosed_compl
  have hx_notK : x₀ ∉ M.core a '' (φs.symm '' ball w₀ r₀)ᶜ := by
    rintro ⟨z, hzK, hzx⟩
    have hzz : z = z₀ := simple_unique_preimage M a hz₀ hzx
    apply hzK; subst hzz; exact ⟨w₀, mem_ball_self hr₀, φs.left_inv hzs⟩
  have hΦ₀_u0 : ∀ u (hu : u ∈ ball (0 : Plane) r₀),
      Φ₀ ⟨(u, 0), Metric.ball_subset_ball (min_le_left _ _) hu, mem_ball_self hr⟩ =
        M.core a (φs.symm (w₀ + u)) := fun u hu => by
    apply Subtype.ext; apply Subtype.ext; rw [hΦ₀_val]
    have hwu : w₀ + u ∈ ball w₀ r₀ := by simpa [mem_ball, dist_eq_norm] using hu
    have hFu0 : F (u, 0) = c (M.core a (φs.symm (w₀ + u))).val.val := by
      simp [F, g, sheetCoordinates] <;> rfl
    change c.symm (F (u,0)) = (M.core a (φs.symm (w₀ + u))).val.val
    rw [hFu0]
    exact c.left_inv (hball_s (Metric.ball_subset_ball (min_le_right _ _) hwu)).2.2
  have hΦ₀_0 : Φ₀ ⟨(0, 0), mem_ball_self hr, mem_ball_self hr⟩ = x₀ := by
    rw [hΦ₀_u0 0 (mem_ball_self hr₀), add_zero, φs.left_inv hzs]
  obtain ⟨δ, hδ, hδ_ball⟩ := Metric.isOpen_iff.mp (hK_cl.isOpen_compl.preimage hΦ₀_emb.continuous)
    ⟨(0, 0), mem_ball_self hr, mem_ball_self hr⟩ (by rw [mem_preimage, hΦ₀_0]; exact hx_notK)
  let r₁ := min r₀ δ
  have hr₁ : 0 < r₁ := lt_min hr₀ hδ
  have hr₁_r : r₁ ≤ r := (min_le_left _ _).trans (min_le_left _ _)
  let Φ : ↥(ball (0 : Plane) r₁ ×ˢ ball (0 : Plane) r₁) → Complement Q := fun k =>
    Φ₀ ⟨k.val, Metric.ball_subset_ball hr₁_r k.2.1, Metric.ball_subset_ball hr₁_r k.2.2⟩
  have hΦ_sub : range Φ ⊆ U := by
    rintro x ⟨k, rfl⟩
    exact (hΦ₀_U ⟨_, rfl⟩).1
  refine ⟨⟨r₁, r₁, hr₁, hr₁, ∅, {0}, Φ, restrict_product_emb hr₁_r hr₁_r Φ₀ hΦ₀_emb, ?_⟩,
    rfl, rfl, hΦ₀_0, hΦ_sub, ?_⟩
  · intro k; constructor
    · intro hk
      obtain ⟨b, z, hz⟩ := mem_iUnion.mp hk
      have hba : b = a := by
        by_contra hne; exact (hΦ₀_U ⟨_, rfl⟩).2 (mem_iUnion.mpr ⟨⟨b, hne⟩, z, hz⟩)
      subst hba
      have hdist : dist (⟨k.val, Metric.ball_subset_ball hr₁_r k.2.1,
          Metric.ball_subset_ball hr₁_r k.2.2⟩ : ↥(ball (0 : Plane) r ×ˢ ball (0 : Plane) r))
          ⟨(0, 0), mem_ball_self hr, mem_ball_self hr⟩ < δ := by
        rw [Subtype.dist_eq, Prod.dist_eq]
        exact max_lt ((mem_ball.mp k.2.1).trans_le (min_le_right _ _))
          ((mem_ball.mp k.2.2).trans_le (min_le_right _ _))
      have hzV : z ∈ φs.symm '' ball w₀ r₀ := by by_contra hc; exact hδ_ball hdist ⟨z, hc, hz⟩
      obtain ⟨w, hw, rfl⟩ := hzV
      have hu' : w - w₀ ∈ ball (0 : Plane) r₀ := by simpa [mem_ball, dist_eq_norm] using hw
      have heq : Φ₀ ⟨(w - w₀, 0), Metric.ball_subset_ball (min_le_left _ _) hu', mem_ball_self hr⟩ = Φ k := by
        rw [hΦ₀_u0 (w - w₀) hu', add_sub_cancel]; exact hz
      exact Or.inr (congrArg Prod.snd (congrArg Subtype.val (hΦ₀_emb.injective heq))).symm
    · rintro (h | h)
      · exact False.elim h
      · have hu : k.1.1 ∈ ball (0 : Plane) r₀ := Metric.ball_subset_ball (min_le_left _ _) k.2.1
        have : Φ k = M.core a (φs.symm (w₀ + k.1.1)) :=
          (congrArg Φ₀ (Subtype.ext (show k.val = (k.val.1, 0) from
            Prod.ext rfl (Set.mem_singleton_iff.mp h)))).trans (hΦ₀_u0 k.1.1 hu)
        rw [this]; exact mem_iUnion.mpr ⟨a, _, rfl⟩
  · intro u hu
    have hu₀ : u ∈ ball (0 : Plane) r₀ := Metric.ball_subset_ball (min_le_left _ _) hu
    have hwu₀ : w₀ + u ∈ ball w₀ r₀ := by simpa [mem_ball, dist_eq_norm] using hu₀
    have hwu : w₀ + u ∈ ball w₀ r_s := Metric.ball_subset_ball (min_le_right _ _) hwu₀
    exact ⟨φs.symm (w₀ + u), (hball_s hwu).2.1, hΦ₀_u0 u hu₀⟩

/-- Geometric-dual intersection chart: `{0} × closedBall 0 r_d` lies on `M.dual a` via an injective patch `σ`. -/
theorem dualPoint_chart {Q : LevelTree} {E : Row3Geometry Q} (M : MovedCores E)
    (a : PortIndex Q 1) :
    ∃ (C : ProductChart M) (r_d : ℝ) (hr_d : 0 < r_d) (hr_lt : r_d < C.r₂)
      (σ : C(closedBall (0 : Plane) r_d, CylinderSphere)),
      C.Z₁ = ∅ ∧ C.Z₂ = {0} ∧
      C.Φ ⟨(0, 0), mem_ball_self C.hr₁, mem_ball_self C.hr₂⟩ = M.core a (M.geometric a).second ∧
      Function.Injective σ ∧
      σ ⟨0, mem_closedBall_self hr_d.le⟩ = (M.geometric a).first ∧
      ∀ v : closedBall (0 : Plane) r_d,
        M.dual a (σ v) = C.Φ ⟨(0, v.val), mem_ball_self C.hr₁,
          Metric.closedBall_subset_ball hr_lt v.property⟩ := by
  let x_d := (M.geometric a).first
  let z₀ := (M.geometric a).second
  let x₀ := M.core a z₀
  have hinc : M.dual a x_d = x₀ := (M.geometric a).transverse.incidence
  have hreg_d : x_d ∈ (M.dual_immersion a).source.regular := by rw [M.dual_regular a]; trivial
  have hreg_c : z₀ ∈ (M.immersion a).source.regular := by rw [M.regular a]; trivial
  let φ_d := (M.dual_immersion a).source.chart x_d
  let φ_c := (M.immersion a).source.chart z₀
  let w_d := φ_d x_d
  let w_c := φ_c z₀
  have hxds : x_d ∈ φ_d.source := (M.dual_immersion a).source.mem_source x_d hreg_d
  have hzcs : z₀ ∈ φ_c.source := (M.immersion a).source.mem_source z₀ hreg_c
  let c := E.charts.chart x₀.val.val
  have hxs : x₀.val.val ∈ c.source := E.charts.mem_source _ ((M.immersion a).image_regular z₀ hreg_c)
  let g_d := sheetCoordinates (coreAmbient E) (M.dual_immersion a).source (M.dual a) x_d (M.dual a x_d)
  let g_c := sheetCoordinates (coreAmbient E) (M.immersion a).source (M.core a) z₀ (M.dual a x_d)
  have hcd_d : ContDiffAt ℝ ∞ g_d w_d := (M.dual_immersion a).smooth x_d hreg_d
  have hcd_c : ContDiffAt ℝ ∞ g_c w_c :=
    (show sheetCoordinates (coreAmbient E) (M.immersion a).source (M.core a) z₀ x₀ = g_c by simp [g_c, hinc]) ▸
      (M.immersion a).smooth z₀ hreg_c
  obtain ⟨e_dc, he_dc⟩ := equivOfDetNeZero
    (intersectionDerivative (M.dual_immersion a) (M.immersion a) x_d z₀)
    (M.geometric a).transverse.determinant_ne
  let eL : FourSpace ≃L[ℝ] FourSpace := (ContinuousLinearEquiv.prodComm ℝ Plane Plane).trans e_dc
  let F : FourSpace → FourSpace := fun p => g_c (w_c + p.1) + g_d (w_d + p.2) - c x₀.val.val
  have hF_df := hasFDerivAt_sheetSum (y₀ := c x₀.val.val) hcd_c hcd_d
  have hf_F : HasFDerivAt F (eL : FourSpace →L[ℝ] FourSpace) (0, 0) := by
    have heq : (fderiv ℝ g_c w_c).coprod (fderiv ℝ g_d w_d) = (eL : FourSpace →L[ℝ] FourSpace) := by
      apply ContinuousLinearMap.ext
      rintro ⟨u, v⟩
      change (fderiv ℝ g_c w_c) u + (fderiv ℝ g_d w_d) v = e_dc (v, u)
      have ha : e_dc (v, u) = (fderiv ℝ g_d w_d) v + (fderiv ℝ g_c w_c) u := by
        change (e_dc : FourSpace →L[ℝ] FourSpace) (v, u) = _; rw [he_dc]; rfl
      rw [ha, add_comm]
    exact heq ▸ hF_df.2
  have hgd_0 : g_d w_d = c x₀.val.val := by
    simp only [g_d, sheetCoordinates, Function.comp_apply, hinc]
    change c (M.dual a (φ_d.symm (φ_d x_d))).val.val = _; rw [φ_d.left_inv hxds, hinc]
  have hgc_0 : g_c w_c = c x₀.val.val := by
    simp only [g_c, sheetCoordinates, Function.comp_apply, hinc]
    change c (M.core a (φ_c.symm (φ_c z₀))).val.val = _; rw [φ_c.left_inv hzcs]
  have hF0 : F (0, 0) = c x₀.val.val := by simp [F, hgd_0, hgc_0]
  obtain ⟨r, hr, Φ₀, hΦ₀_emb, hΦ₀_U, hΦ₀_val⟩ := lift_ift_to_complement x₀ (M.off_boundary a z₀)
    ((M.immersion a).image_regular z₀ hreg_c) F eL hF_df.1 hf_F hF0
    (otherCores M a)ᶜ (isClosed_otherCores M a).isOpen_compl (core_not_mem_otherCores M a z₀)
  obtain ⟨rc, hrc, hbc⟩ := Metric.isOpen_iff.mp
    (φ_c.symm.continuousOn.isOpen_inter_preimage φ_c.open_target
      (c.open_source.preimage ((continuous_subtype_val.comp continuous_subtype_val).comp (M.core a).continuous)))
    w_c ⟨φ_c.map_source hzcs, by rw [mem_preimage, φ_c.left_inv hzcs]; exact hxs⟩
  obtain ⟨rd, hrd, hbd⟩ := Metric.isOpen_iff.mp
    (φ_d.symm.continuousOn.isOpen_inter_preimage φ_d.open_target
      (c.open_source.preimage ((continuous_subtype_val.comp continuous_subtype_val).comp (M.dual a).continuous)))
    w_d ⟨φ_d.map_source hxds, by
      rw [mem_preimage, φ_d.left_inv hxds]
      change (M.dual a x_d).val.val ∈ c.source
      rw [hinc]
      exact hxs⟩
  let r₀ := min r (min rc rd)
  have hr₀ : 0 < r₀ := lt_min hr (lt_min hrc hrd)
  have hr₀_r : r₀ ≤ r := min_le_left _ _
  have hr₀_c : r₀ ≤ rc := (min_le_right _ _).trans (min_le_left _ _)
  have hr₀_d : r₀ ≤ rd := (min_le_right _ _).trans (min_le_right _ _)
  have hVc_open : IsOpen (φ_c.symm '' ball w_c r₀) :=
    (φ_c.symm.isOpen_image_iff_of_subset_source
      ((Metric.ball_subset_ball hr₀_c).trans (hbc.trans inter_subset_left))).mpr isOpen_ball
  have hK_cl : IsClosed (M.core a '' (φ_c.symm '' ball w_c r₀)ᶜ) :=
    (M.core_proper a).isClosedMap _ hVc_open.isClosed_compl
  have hx_notK : x₀ ∉ M.core a '' (φ_c.symm '' ball w_c r₀)ᶜ := by
    rintro ⟨z, hzK, hzx⟩
    have hzz : z = z₀ := simple_unique_preimage M a (dual_second_not_double M a) hzx
    apply hzK; subst hzz; exact ⟨w_c, mem_ball_self hr₀, φ_c.left_inv hzcs⟩
  have hΦ₀_u0 : ∀ u (hu : u ∈ ball (0 : Plane) r₀),
      Φ₀ ⟨(u, 0), Metric.ball_subset_ball hr₀_r hu, mem_ball_self hr⟩ = M.core a (φ_c.symm (w_c + u)) := fun u hu => by
    apply Subtype.ext; apply Subtype.ext; rw [hΦ₀_val]
    have hwu : w_c + u ∈ ball w_c rc := Metric.ball_subset_ball hr₀_c (by simpa [mem_ball, dist_eq_norm] using hu)
    have hFu : F (u, 0) = c (M.core a (φ_c.symm (w_c + u))).val.val := by
      simp [F, hgd_0, g_c, sheetCoordinates, hinc]; rfl
    change c.symm (F (u,0)) = (M.core a (φ_c.symm (w_c + u))).val.val
    rw [hFu]
    exact c.left_inv (hbc hwu).2
  have hΦ₀_0v : ∀ v (hv : v ∈ ball (0 : Plane) r₀),
      Φ₀ ⟨(0, v), mem_ball_self hr, Metric.ball_subset_ball hr₀_r hv⟩ = M.dual a (φ_d.symm (w_d + v)) := fun v hv => by
    apply Subtype.ext; apply Subtype.ext; rw [hΦ₀_val]
    have hwv : w_d + v ∈ ball w_d rd := Metric.ball_subset_ball hr₀_d (by simpa [mem_ball, dist_eq_norm] using hv)
    have hFv : F (0, v) = c (M.dual a (φ_d.symm (w_d + v))).val.val := by
      simp [F, hgc_0, g_d, sheetCoordinates, hinc]; rfl
    change c.symm (F (0,v)) = (M.dual a (φ_d.symm (w_d + v))).val.val
    rw [hFv]
    exact c.left_inv (hbd hwv).2
  have hΦ₀_0 : Φ₀ ⟨(0, 0), mem_ball_self hr, mem_ball_self hr⟩ = x₀ := by
    rw [hΦ₀_u0 0 (mem_ball_self hr₀), add_zero, φ_c.left_inv hzcs]
  obtain ⟨δ, hδ, hδ_ball⟩ := Metric.isOpen_iff.mp (hK_cl.isOpen_compl.preimage hΦ₀_emb.continuous)
    ⟨(0, 0), mem_ball_self hr, mem_ball_self hr⟩ (by rw [mem_preimage, hΦ₀_0]; exact hx_notK)
  let r₁ := min r₀ δ
  have hr₁ : 0 < r₁ := lt_min hr₀ hδ
  have hr₁_r : r₁ ≤ r := (min_le_left _ _).trans hr₀_r
  let Φ : ↥(ball (0 : Plane) r₁ ×ˢ ball (0 : Plane) r₁) → Complement Q := fun k =>
    Φ₀ ⟨k.val, Metric.ball_subset_ball hr₁_r k.2.1, Metric.ball_subset_ball hr₁_r k.2.2⟩
  let r_d := r₁ / 2
  have hr_d : 0 < r_d := half_pos hr₁
  have hr_lt : r_d < r₁ := half_lt_self hr₁
  have hmem_d : ∀ v : closedBall (0 : Plane) r_d, w_d + v.val ∈ φ_d.target := fun v =>
    (hbd (Metric.ball_subset_ball hr₀_d (by
      have hv₀ : v.val ∈ ball (0 : Plane) r₀ :=
        Metric.ball_subset_ball (min_le_left _ _) (Metric.closedBall_subset_ball hr_lt v.property)
      simpa [mem_ball, dist_eq_norm] using hv₀))).1
  let σ : C(closedBall (0 : Plane) r_d, CylinderSphere) :=
    ⟨fun v => φ_d.symm (w_d + v.val),
      φ_d.symm.continuousOn.comp_continuous (continuous_const.add continuous_subtype_val) hmem_d⟩
  refine ⟨⟨r₁, r₁, hr₁, hr₁, ∅, {0}, Φ, restrict_product_emb hr₁_r hr₁_r Φ₀ hΦ₀_emb, ?_⟩,
    r_d, hr_d, hr_lt, σ, rfl, rfl, hΦ₀_0, ?_, ?_, ?_⟩
  · intro k; constructor
    · intro hk
      obtain ⟨b, z, hz⟩ := mem_iUnion.mp hk
      have hba : b = a := by
        by_contra hne; exact hΦ₀_U ⟨_, rfl⟩ (mem_iUnion.mpr ⟨⟨b, hne⟩, z, hz⟩)
      subst hba
      have hdist : dist (⟨k.val, Metric.ball_subset_ball hr₁_r k.2.1,
          Metric.ball_subset_ball hr₁_r k.2.2⟩ : ↥(ball (0 : Plane) r ×ˢ ball (0 : Plane) r))
          ⟨(0, 0), mem_ball_self hr, mem_ball_self hr⟩ < δ := by
        rw [Subtype.dist_eq, Prod.dist_eq]
        exact max_lt ((mem_ball.mp k.2.1).trans_le (min_le_right _ _))
          ((mem_ball.mp k.2.2).trans_le (min_le_right _ _))
      have hzV : z ∈ φ_c.symm '' ball w_c r₀ := by by_contra hc; exact hδ_ball hdist ⟨z, hc, hz⟩
      obtain ⟨w, hw, rfl⟩ := hzV
      have hu' : w - w_c ∈ ball (0 : Plane) r₀ := by simpa [mem_ball, dist_eq_norm] using hw
      have heq : Φ₀ ⟨(w - w_c, 0), Metric.ball_subset_ball hr₀_r hu', mem_ball_self hr⟩ = Φ k := by
        rw [hΦ₀_u0 (w - w_c) hu', add_sub_cancel]; exact hz
      exact Or.inr (congrArg Prod.snd (congrArg Subtype.val (hΦ₀_emb.injective heq))).symm
    · rintro (h | h)
      · exact False.elim h
      · have hu : k.1.1 ∈ ball (0 : Plane) r₀ := Metric.ball_subset_ball (min_le_left _ _) k.2.1
        have : Φ k = M.core a (φ_c.symm (w_c + k.1.1)) :=
          (congrArg Φ₀ (Subtype.ext (show k.val = (k.val.1, 0) from
            Prod.ext rfl (Set.mem_singleton_iff.mp h)))).trans (hΦ₀_u0 k.1.1 hu)
        rw [this]; exact mem_iUnion.mpr ⟨a, _, rfl⟩
  · intro v₁ v₂ hv
    exact Subtype.ext (add_left_cancel (φ_d.symm.injOn (hmem_d v₁) (hmem_d v₂) hv))
  · change φ_d.symm (w_d + 0) = x_d; rw [add_zero, φ_d.left_inv hxds]
  · intro v
    exact (hΦ₀_0v v.val (Metric.ball_subset_ball (min_le_left _ _)
      (Metric.closedBall_subset_ball hr_lt v.property))).symm

end Poincare4D.Row34R3
