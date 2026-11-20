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

/-- Double-point product chart (`Z₁ = {0}, Z₂ = {0}`). -/
theorem doublePoint_chart {Q : LevelTree} {E : Row3Geometry Q} (M : MovedCores E)
    (a : PortIndex Q 1) (i : Fin (M.crossings a).count)
    (U : Set (Complement Q)) (hU : IsOpen U)
    (hxU : M.core a ((M.crossings a).first i) ∈ U) :
    ∃ C : ProductChart M, C.Z₁ = {0} ∧ C.Z₂ = {0} ∧
      C.Φ ⟨(0, 0), mem_ball_self C.hr₁, mem_ball_self C.hr₂⟩ = M.core a ((M.crossings a).first i) ∧
      range C.Φ ⊆ U ∧
      (∀ u (hu : u ∈ ball (0 : Plane) C.r₁), u ≠ 0 →
        ∃ z ∉ doublePoints M a, C.Φ ⟨(u, 0), hu, mem_ball_self C.hr₂⟩ = M.core a z) ∧
      (∀ v (hv : v ∈ ball (0 : Plane) C.r₂), v ≠ 0 →
        ∃ z ∉ doublePoints M a, C.Φ ⟨(0, v), mem_ball_self C.hr₁, hv⟩ = M.core a z) := by
  let z₁ := (M.crossings a).first i
  let z₂ := (M.crossings a).second i
  let x₀ := M.core a z₁
  have hinc : M.core a z₁ = M.core a z₂ := ((M.crossings a).transverse i).incidence
  have hreg1 : z₁ ∈ (M.immersion a).source.regular := by rw [M.regular a]; trivial
  have hreg2 : z₂ ∈ (M.immersion a).source.regular := by rw [M.regular a]; trivial
  let φ₁ := (M.immersion a).source.chart z₁
  let φ₂ := (M.immersion a).source.chart z₂
  let w₁ := φ₁ z₁
  let w₂ := φ₂ z₂
  have hz1s : z₁ ∈ φ₁.source := (M.immersion a).source.mem_source z₁ hreg1
  have hz2s : z₂ ∈ φ₂.source := (M.immersion a).source.mem_source z₂ hreg2
  let c := E.charts.chart x₀.val.val
  have hxs : x₀.val.val ∈ c.source := E.charts.mem_source _ ((M.immersion a).image_regular z₁ hreg1)
  let g₁ := sheetCoordinates (coreAmbient E) (M.immersion a).source (M.core a) z₁ x₀
  let g₂ := sheetCoordinates (coreAmbient E) (M.immersion a).source (M.core a) z₂ x₀
  have hcd1 : ContDiffAt ℝ ∞ g₁ w₁ := (M.immersion a).smooth z₁ hreg1
  have hcd2 : ContDiffAt ℝ ∞ g₂ w₂ := by
    change ContDiffAt ℝ ∞
      (sheetCoordinates (coreAmbient E) (M.immersion a).source (M.core a) z₂ (M.core a z₁)) w₂
    rw [hinc]
    exact (M.immersion a).smooth z₂ hreg2
  obtain ⟨eL, heL⟩ := equivOfDetNeZero
    (intersectionDerivative (M.immersion a) (M.immersion a) z₁ z₂)
    ((M.crossings a).transverse i).determinant_ne
  let F : FourSpace → FourSpace := fun p => g₁ (w₁ + p.1) + g₂ (w₂ + p.2) - c x₀.val.val
  have hF_df := hasFDerivAt_sheetSum (y₀ := c x₀.val.val) hcd1 hcd2
  have hf_F : HasFDerivAt F (eL : FourSpace →L[ℝ] FourSpace) (0, 0) :=
    (show (fderiv ℝ g₁ w₁).coprod (fderiv ℝ g₂ w₂) = (eL : FourSpace →L[ℝ] FourSpace) by
      rw [heL]; rfl) ▸ hF_df.2
  have hg1_0 : g₁ w₁ = c x₀.val.val := by
    simp only [g₁, sheetCoordinates, Function.comp_apply]
    change c (M.core a (φ₁.symm (φ₁ z₁))).val.val = _; rw [φ₁.left_inv hz1s]
  have hg2_0 : g₂ w₂ = c x₀.val.val := by
    simp only [g₂, sheetCoordinates, Function.comp_apply]
    change c (M.core a (φ₂.symm (φ₂ z₂))).val.val = _; rw [φ₂.left_inv hz2s, ← hinc]
  have hF0 : F (0, 0) = c x₀.val.val := by simp [F, hg1_0, hg2_0]
  obtain ⟨r, hr, Φ₀, hΦ₀_emb, hΦ₀_U, hΦ₀_val⟩ := lift_ift_to_complement x₀ (M.off_boundary a z₁)
    ((M.immersion a).image_regular z₁ hreg1) F eL hF_df.1 hf_F hF0
    (U ∩ (otherCores M a)ᶜ) (hU.inter (isClosed_otherCores M a).isOpen_compl)
    ⟨hxU, core_not_mem_otherCores M a z₁⟩
  obtain ⟨rs1, hrs1, hbs1⟩ := Metric.isOpen_iff.mp
    (φ₁.symm.continuousOn.isOpen_inter_preimage φ₁.open_target
      (((finite_doublePoints M a).sdiff.isClosed.isOpen_compl).inter
        (c.open_source.preimage ((continuous_subtype_val.comp continuous_subtype_val).comp (M.core a).continuous))))
    w₁ ⟨φ₁.map_source hz1s, by rw [mem_preimage, φ₁.left_inv hz1s]; exact ⟨fun h => h.2 rfl, hxs⟩⟩
  obtain ⟨rs2, hrs2, hbs2⟩ := Metric.isOpen_iff.mp
    (φ₂.symm.continuousOn.isOpen_inter_preimage φ₂.open_target
      (((finite_doublePoints M a).sdiff.isClosed.isOpen_compl).inter
        (c.open_source.preimage ((continuous_subtype_val.comp continuous_subtype_val).comp (M.core a).continuous))))
    w₂ ⟨φ₂.map_source hz2s, by
      rw [mem_preimage, φ₂.left_inv hz2s]
      refine ⟨fun h => h.2 rfl, ?_⟩
      change (M.core a z₂).val.val ∈ c.source
      rw [← hinc]
      exact hxs⟩
  let r₀ := min r (min rs1 rs2)
  have hr₀ : 0 < r₀ := lt_min hr (lt_min hrs1 hrs2)
  have hr₀_r : r₀ ≤ r := min_le_left _ _
  have hr₀_1 : r₀ ≤ rs1 := (min_le_right _ _).trans (min_le_left _ _)
  have hr₀_2 : r₀ ≤ rs2 := (min_le_right _ _).trans (min_le_right _ _)
  have hV1_open : IsOpen (φ₁.symm '' ball w₁ r₀) :=
    (φ₁.symm.isOpen_image_iff_of_subset_source
      ((Metric.ball_subset_ball hr₀_1).trans (hbs1.trans inter_subset_left))).mpr isOpen_ball
  have hV2_open : IsOpen (φ₂.symm '' ball w₂ r₀) :=
    (φ₂.symm.isOpen_image_iff_of_subset_source
      ((Metric.ball_subset_ball hr₀_2).trans (hbs2.trans inter_subset_left))).mpr isOpen_ball
  have hK_cl : IsClosed (M.core a '' (φ₁.symm '' ball w₁ r₀ ∪ φ₂.symm '' ball w₂ r₀)ᶜ) :=
    (M.core_proper a).isClosedMap _ (hV1_open.union hV2_open).isClosed_compl
  have hx_notK : x₀ ∉ M.core a '' (φ₁.symm '' ball w₁ r₀ ∪ φ₂.symm '' ball w₂ r₀)ᶜ := by
    rintro ⟨z, hzK, hzx⟩
    apply hzK
    rcases double_preimages M a i hzx with rfl | rfl
    · exact Or.inl ⟨w₁, mem_ball_self hr₀, φ₁.left_inv hz1s⟩
    · exact Or.inr ⟨w₂, mem_ball_self hr₀, φ₂.left_inv hz2s⟩
  have hΦ₀_u0 : ∀ u (hu : u ∈ ball (0 : Plane) r₀),
      Φ₀ ⟨(u, 0), Metric.ball_subset_ball hr₀_r hu, mem_ball_self hr⟩ = M.core a (φ₁.symm (w₁ + u)) := fun u hu => by
    apply Subtype.ext; apply Subtype.ext; rw [hΦ₀_val]
    have hwu : w₁ + u ∈ ball w₁ rs1 := Metric.ball_subset_ball hr₀_1 (by simpa [mem_ball, dist_eq_norm] using hu)
    have hFu : F (u, 0) = c (M.core a (φ₁.symm (w₁ + u))).val.val := by
      simp [F, hg2_0, g₁, sheetCoordinates] <;> rfl
    change c.symm (F (u,0)) = (M.core a (φ₁.symm (w₁ + u))).val.val
    rw [hFu]
    exact c.left_inv (hbs1 hwu).2.2
  have hΦ₀_0v : ∀ v (hv : v ∈ ball (0 : Plane) r₀),
      Φ₀ ⟨(0, v), mem_ball_self hr, Metric.ball_subset_ball hr₀_r hv⟩ = M.core a (φ₂.symm (w₂ + v)) := fun v hv => by
    apply Subtype.ext; apply Subtype.ext; rw [hΦ₀_val]
    have hwv : w₂ + v ∈ ball w₂ rs2 := Metric.ball_subset_ball hr₀_2 (by simpa [mem_ball, dist_eq_norm] using hv)
    have hFv : F (0, v) = c (M.core a (φ₂.symm (w₂ + v))).val.val := by
      simp [F, hg1_0, g₂, sheetCoordinates] <;> rfl
    change c.symm (F (0,v)) = (M.core a (φ₂.symm (w₂ + v))).val.val
    rw [hFv]
    exact c.left_inv (hbs2 hwv).2.2
  have hΦ₀_0 : Φ₀ ⟨(0, 0), mem_ball_self hr, mem_ball_self hr⟩ = x₀ := by
    rw [hΦ₀_u0 0 (mem_ball_self hr₀), add_zero, φ₁.left_inv hz1s]
  obtain ⟨δ, hδ, hδ_ball⟩ := Metric.isOpen_iff.mp (hK_cl.isOpen_compl.preimage hΦ₀_emb.continuous)
    ⟨(0, 0), mem_ball_self hr, mem_ball_self hr⟩ (by rw [mem_preimage, hΦ₀_0]; exact hx_notK)
  let r₁ := min r₀ δ
  have hr₁ : 0 < r₁ := lt_min hr₀ hδ
  have hr₁_r : r₁ ≤ r := (min_le_left _ _).trans hr₀_r
  let Φ : ↥(ball (0 : Plane) r₁ ×ˢ ball (0 : Plane) r₁) → Complement Q := fun k =>
    Φ₀ ⟨k.val, Metric.ball_subset_ball hr₁_r k.2.1, Metric.ball_subset_ball hr₁_r k.2.2⟩
  have hΦ_sub : range Φ ⊆ U := by
    rintro x ⟨k,rfl⟩
    exact (hΦ₀_U ⟨_,rfl⟩).1
  refine ⟨⟨r₁, r₁, hr₁, hr₁, {0}, {0}, Φ, restrict_product_emb hr₁_r hr₁_r Φ₀ hΦ₀_emb, ?_⟩,
    rfl, rfl, hΦ₀_0, hΦ_sub, ?_, ?_⟩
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
      have hzV : z ∈ φ₁.symm '' ball w₁ r₀ ∪ φ₂.symm '' ball w₂ r₀ := by
        by_contra hc; exact hδ_ball hdist ⟨z, hc, hz⟩
      rcases hzV with ⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩
      · have hu' : w - w₁ ∈ ball (0 : Plane) r₀ := by simpa [mem_ball, dist_eq_norm] using hw
        have heq : Φ₀ ⟨(w - w₁, 0), Metric.ball_subset_ball hr₀_r hu', mem_ball_self hr⟩ = Φ k := by
          rw [hΦ₀_u0 (w - w₁) hu', add_sub_cancel]; exact hz
        exact Or.inr (congrArg Prod.snd (congrArg Subtype.val (hΦ₀_emb.injective heq))).symm
      · have hv' : w - w₂ ∈ ball (0 : Plane) r₀ := by simpa [mem_ball, dist_eq_norm] using hw
        have heq : Φ₀ ⟨(0, w - w₂), mem_ball_self hr, Metric.ball_subset_ball hr₀_r hv'⟩ = Φ k := by
          rw [hΦ₀_0v (w - w₂) hv', add_sub_cancel]; exact hz
        exact Or.inl (congrArg Prod.fst (congrArg Subtype.val (hΦ₀_emb.injective heq))).symm
    · rintro (h1 | h2)
      · have hv : k.1.2 ∈ ball (0 : Plane) r₀ := Metric.ball_subset_ball (min_le_left _ _) k.2.2
        have : Φ k = M.core a (φ₂.symm (w₂ + k.1.2)) :=
          (congrArg Φ₀ (Subtype.ext (show k.val = (0, k.val.2) from
            Prod.ext (Set.mem_singleton_iff.mp h1) rfl))).trans (hΦ₀_0v k.1.2 hv)
        rw [this]; exact mem_iUnion.mpr ⟨a, _, rfl⟩
      · have hu : k.1.1 ∈ ball (0 : Plane) r₀ := Metric.ball_subset_ball (min_le_left _ _) k.2.1
        have : Φ k = M.core a (φ₁.symm (w₁ + k.1.1)) :=
          (congrArg Φ₀ (Subtype.ext (show k.val = (k.val.1, 0) from
            Prod.ext rfl (Set.mem_singleton_iff.mp h2)))).trans (hΦ₀_u0 k.1.1 hu)
        rw [this]; exact mem_iUnion.mpr ⟨a, _, rfl⟩
  · intro u hu hu0
    have hu₀ : u ∈ ball (0 : Plane) r₀ := Metric.ball_subset_ball (min_le_left _ _) hu
    have hwu : w₁ + u ∈ ball w₁ rs1 := Metric.ball_subset_ball hr₀_1 (by simpa [mem_ball, dist_eq_norm] using hu₀)
    have hne : φ₁.symm (w₁ + u) ≠ z₁ := fun h => hu0 (by
      have h1 := congrArg φ₁ h; rw [φ₁.right_inv (hbs1 hwu).1] at h1
      exact add_left_cancel (show w₁ + u = w₁ + 0 by rw [add_zero]; exact h1))
    exact ⟨φ₁.symm (w₁ + u), fun hd => (hbs1 hwu).2.1 ⟨hd, fun hh => hne (Eq.symm hh)⟩, hΦ₀_u0 u hu₀⟩
  · intro v hv hv0
    have hv₀ : v ∈ ball (0 : Plane) r₀ := Metric.ball_subset_ball (min_le_left _ _) hv
    have hwv : w₂ + v ∈ ball w₂ rs2 := Metric.ball_subset_ball hr₀_2 (by simpa [mem_ball, dist_eq_norm] using hv₀)
    have hne : φ₂.symm (w₂ + v) ≠ z₂ := fun h => hv0 (by
      have h1 := congrArg φ₂ h; rw [φ₂.right_inv (hbs2 hwv).1] at h1
      exact add_left_cancel (show w₂ + v = w₂ + 0 by rw [add_zero]; exact h1))
    exact ⟨φ₂.symm (w₂ + v), fun hd => (hbs2 hwv).2.1 ⟨hd, fun hh => hne (Eq.symm hh)⟩, hΦ₀_0v v hv₀⟩

end Poincare4D.Row34R3
