import I5XContourLeaf

noncomputable section
set_option autoImplicit false

open Set Function Filter Topology TopologicalSpace Metric
open scoped ContDiff Manifold

namespace Poincare4D.H1.Handle.I5X

open DifferentialGeometry.Topology.PlanarJordan

/-- Nonzero real-valued planar differentials are onto. -/
theorem planar_scalar_surj {g : Disk 2 → ℝ} {x : Disk 2}
    (h : fderiv ℝ g x ≠ 0) : Surjective (fderiv ℝ g x) := by
  obtain ⟨v, hv⟩ := DFunLike.ne_iff.mp h
  have hn : (fderiv ℝ g x) v ≠ 0 := by simpa only [zero_apply] using hv
  intro t
  refine ⟨(t / fderiv ℝ g x v) • v, ?_⟩
  rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hn]

private def rotEquiv (α β : ℝ) (h : α ^ 2 + β ^ 2 ≠ 0) : Disk 2 ≃L[ℝ] ℝ × ℝ :=
  let d := α ^ 2 + β ^ 2
  let fwd : Disk 2 →ₗ[ℝ] ℝ × ℝ :=
    { toFun := fun v => (α * v.ofLp 0 + β * v.ofLp 1, -β * v.ofLp 0 + α * v.ofLp 1)
      map_add' := fun u v => by ext <;> simp <;> ring
      map_smul' := fun c v => by ext <;> simp <;> ring }
  let inv : ℝ × ℝ →ₗ[ℝ] Disk 2 :=
    { toFun := fun p =>
        (EuclideanSpace.equiv (Fin 2) ℝ).symm
          ![(α * p.1 - β * p.2) / d, (β * p.1 + α * p.2) / d]
      map_add' := fun p q => by
        ext i; fin_cases i <;> simp [d] <;> ring
      map_smul' := fun c p => by
        ext i; fin_cases i <;> simp [d] <;> ring }
  LinearEquiv.toContinuousLinearEquiv
    { toLinearMap := fwd
      invFun := inv
      left_inv := fun v => by
        ext i; fin_cases i
        · change (α * (α * v.ofLp 0 + β * v.ofLp 1) - β * (-β * v.ofLp 0 + α * v.ofLp 1)) / d = v.ofLp 0
          have : α * (α * v.ofLp 0 + β * v.ofLp 1) - β * (-β * v.ofLp 0 + α * v.ofLp 1) = d * v.ofLp 0 := by
            unfold d; ring
          rw [this, mul_div_cancel_left₀ _ h]
        · change (β * (α * v.ofLp 0 + β * v.ofLp 1) + α * (-β * v.ofLp 0 + α * v.ofLp 1)) / d = v.ofLp 1
          have : β * (α * v.ofLp 0 + β * v.ofLp 1) + α * (-β * v.ofLp 0 + α * v.ofLp 1) = d * v.ofLp 1 := by
            unfold d; ring
          rw [this, mul_div_cancel_left₀ _ h]
      right_inv := fun p => by
        ext
        · change α * ((α * p.1 - β * p.2) / d) + β * ((β * p.1 + α * p.2) / d) = p.1
          unfold d; field_simp [h]; ring
        · change -β * ((α * p.1 - β * p.2) / d) + α * ((β * p.1 + α * p.2) / d) = p.2
          unfold d; field_simp [h]; ring }

/-- The actual interior zero level is locally connected. The proof is the
paired regular-level chart argument with only the scalar data. -/
theorem contourLevel_locallyConnected {g : Disk 2 → ℝ} (hg : ContDiff ℝ ∞ g)
    (hr : ∀ z ∈ contourLevel g, fderiv ℝ g z ≠ 0) :
    LocallyConnectedSpace (contourLevel g) := by
  rw [locallyConnectedSpace_iff_connected_subsets]
  intro z₀ U₀ hU₀
  rw [nhds_induced, Filter.mem_comap] at hU₀
  obtain ⟨W₀, hW₀, hW₀sub⟩ := hU₀
  obtain ⟨W, hWsub₀, hWopen, hz₀W⟩ := _root_.mem_nhds_iff.mp hW₀
  have hWsub : (Subtype.val ⁻¹' W : Set (contourLevel g)) ⊆ U₀ :=
    (preimage_mono hWsub₀).trans hW₀sub
  let L := fderiv ℝ g z₀.val
  have hLne : L ≠ 0 := hr z₀.val z₀.property
  let e₀ : Disk 2 := EuclideanSpace.single 0 1
  let e₁ : Disk 2 := EuclideanSpace.single 1 1
  let α : ℝ := L e₀
  let β : ℝ := L e₁
  have hαβ : α ^ 2 + β ^ 2 ≠ 0 := by
    intro h0
    have hα : α = 0 := by nlinarith [sq_nonneg α, sq_nonneg β]
    have hβ : β = 0 := by nlinarith [sq_nonneg α, sq_nonneg β]
    apply hLne
    ext v
    have hv : v = v.ofLp 0 • e₀ + v.ofLp 1 • e₁ := by
      ext i; fin_cases i <;> simp [e₀, e₁]
    rw [hv, map_add, map_smul, map_smul]
    change v.ofLp 0 * α + v.ofLp 1 * β = 0
    rw [hα, hβ]; ring
  let eL : Disk 2 ≃L[ℝ] ℝ × ℝ := rotEquiv α β hαβ
  let L₂ : Disk 2 →L[ℝ] ℝ := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp eL.toContinuousLinearMap
  let F : Disk 2 → ℝ × ℝ := fun z => (g z, L₂ z)
  have hL_eq : L = (ContinuousLinearMap.fst ℝ ℝ ℝ).comp eL.toContinuousLinearMap := by
    ext v
    have hv : v = v.ofLp 0 • e₀ + v.ofLp 1 • e₁ := by
      ext i; fin_cases i <;> simp [e₀, e₁]
    conv_lhs => rw [hv]
    rw [map_add, map_smul, map_smul]
    change v.ofLp 0 * α + v.ofLp 1 * β = α * v.ofLp 0 + β * v.ofLp 1
    ring
  have hF_strict : HasStrictFDerivAt F (eL : Disk 2 →L[ℝ] ℝ × ℝ) z₀.val := by
    have hg_strict : HasStrictFDerivAt g L z₀.val := hg.contDiffAt.hasStrictFDerivAt (by simp)
    have hL2_strict : HasStrictFDerivAt L₂ L₂ z₀.val := L₂.hasStrictFDerivAt
    have hprod := hg_strict.prodMk hL2_strict
    have hclm : L.prod L₂ = (eL : Disk 2 →L[ℝ] ℝ × ℝ) := by
      ext v
      · simp [hL_eq]
      · rfl
    rwa [hclm] at hprod
  let Φ := hF_strict.toOpenPartialHomeomorph F
  have hz₀_src : z₀.val ∈ Φ.source := hF_strict.mem_toOpenPartialHomeomorph_source
  let W₁ : Set (Disk 2) := W ∩ ball 0 1 ∩ Φ.source
  have hW₁_open : IsOpen W₁ := (hWopen.inter isOpen_ball).inter Φ.open_source
  have hz₀_W₁ : z₀.val ∈ W₁ := ⟨⟨hz₀W, z₀.property.1⟩, hz₀_src⟩
  -- Cleanly construct open box in Φ '' W₁ around Φ z₀
  have hImgOpen : IsOpen (Φ '' W₁) := Φ.isOpen_image_of_subset_source hW₁_open inter_subset_right
  have hΦz₀ : Φ z₀.val ∈ Φ '' W₁ := ⟨z₀.val, hz₀_W₁, rfl⟩
  have hgz₀ : g z₀.val = (0 : ℝ) := z₀.property.2
  obtain ⟨δ, hδpos, hbox⟩ := Metric.isOpen_iff.mp hImgOpen (Φ z₀.val) hΦz₀
  let Bbox : Set (ℝ × ℝ) := Ioo ((0 : ℝ) - δ / 2) ((0 : ℝ) + δ / 2) ×ˢ Ioo (L₂ z₀.val - δ / 2) (L₂ z₀.val + δ / 2)
  have hBbox_sub : Bbox ⊆ Φ '' W₁ := by
    rintro ⟨a, b⟩ ⟨ha, hb⟩
    apply hbox
    rw [mem_ball, Prod.dist_eq, max_lt_iff]
    change |a - g z₀.val| < δ ∧ |b - L₂ z₀.val| < δ
    rw [hgz₀]
    exact ⟨abs_lt.mpr ⟨by linarith [ha.1], by linarith [ha.2]⟩,
      abs_lt.mpr ⟨by linarith [hb.1], by linarith [hb.2]⟩⟩
  let seg : Set (ℝ × ℝ) := {(0 : ℝ)} ×ˢ Ioo (L₂ z₀.val - δ / 2) (L₂ z₀.val + δ / 2)
  have hseg_sub : seg ⊆ Bbox := fun p hp => by
    have hp1 : p.1 = (0 : ℝ) := hp.1
    exact ⟨⟨by linarith, by linarith⟩, hp.2⟩
  let V_sub : Set (contourLevel g) := Subtype.val ⁻¹' (Φ.symm '' seg)
  refine ⟨V_sub, ?_, ?_, ?_⟩
  · -- V_sub ∈ 𝓝 z₀
    have hO_open : IsOpen (Φ.symm '' Bbox) := by
      have hBbox_t : Bbox ⊆ Φ.target :=
        hBbox_sub.trans (image_subset_iff.mpr fun z hz => Φ.map_source hz.2)
      exact Φ.symm.isOpen_image_of_subset_source (isOpen_Ioo.prod isOpen_Ioo) hBbox_t
    have hz₀_O : z₀.val ∈ Φ.symm '' Bbox := by
      refine ⟨Φ z₀.val, ?_, Φ.left_inv hz₀_src⟩
      have hΦval : Φ z₀.val = (g z₀.val, L₂ z₀.val) := rfl
      rw [hΦval, hgz₀]
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    have hpre_eq : (Subtype.val ⁻¹' (Φ.symm '' Bbox) : Set (contourLevel g)) = V_sub := by
      ext z
      simp only [mem_preimage, V_sub]
      constructor
      · rintro ⟨p, hp, hzp⟩
        refine ⟨p, ⟨?_, hp.2⟩, hzp⟩
        have hp_t : p ∈ Φ.target := by
          obtain ⟨w, hw, hwp⟩ := hBbox_sub hp
          rw [← hwp]; exact Φ.map_source hw.2
        have hΦz : Φ z.val = p := by rw [← hzp, Φ.right_inv hp_t]
        have hgz : g z.val = (0 : ℝ) := z.property.2
        have hp1 : p.1 = g z.val := (congrArg Prod.fst hΦz).symm
        exact hp1.trans hgz
      · rintro ⟨p, hp, hzp⟩
        exact ⟨p, hseg_sub hp, hzp⟩
    rw [← hpre_eq]
    exact (hO_open.preimage continuous_subtype_val).mem_nhds hz₀_O
  · -- IsPreconnected V_sub
    have hseg_conn : IsConnected seg :=
      isConnected_singleton.prod (isConnected_Ioo (by linarith))
    have hseg_t : seg ⊆ Φ.target := fun p hp => by
      obtain ⟨w, hwW₁, hwp⟩ := hBbox_sub (hseg_sub hp); rw [← hwp]; exact Φ.map_source hwW₁.2
    have himg_conn : IsConnected (Φ.symm '' seg) :=
      hseg_conn.image Φ.symm (Φ.continuousOn_invFun.mono hseg_t)
    have himg_sub : Φ.symm '' seg ⊆ contourLevel g := by
      rintro y ⟨p, hp, rfl⟩
      obtain ⟨w, hwW₁, hwp⟩ := hBbox_sub (hseg_sub hp)
      rw [show Φ.symm p = w by rw [← hwp, Φ.left_inv hwW₁.2]]
      exact ⟨hwW₁.1.2, (congrArg Prod.fst hwp).trans hp.1⟩
    have hV_img : (Subtype.val : contourLevel g → Disk 2) '' V_sub = Φ.symm '' seg := by
      rw [Subtype.image_preimage_coe, inter_eq_right.mpr himg_sub]
    exact (Topology.IsInducing.subtypeVal.isPreconnected_image).mp
      (hV_img.symm ▸ himg_conn.isPreconnected)
  · -- V_sub ⊆ U₀
    intro z hz
    obtain ⟨p, hp, hzp⟩ := hz
    obtain ⟨w, hwW₁, hwp⟩ := hBbox_sub (hseg_sub hp)
    have hzw : w = z.val := by rw [← hzp, ← hwp, Φ.left_inv hwW₁.2]
    apply hWsub; change z.val ∈ W; rw [← hzw]; exact hwW₁.1.1

def contourComponents (g : Disk 2 → ℝ) : Set (Set (Disk 2)) :=
  {C | ∃ z ∈ contourLevel g, C = connectedComponentIn (contourLevel g) z}

theorem contour_component_subset {g : Disk 2 → ℝ} (C : contourComponents g) :
    C.val ⊆ contourLevel g := by
  obtain ⟨z, hz, hc⟩ := C.property
  rw [hc]
  exact connectedComponentIn_subset _ _

theorem contourComponents_finite {g : Disk 2 → ℝ} (hg : ContDiff ℝ ∞ g)
    (hcompact : IsCompact (contourLevel g))
    (hr : ∀ z ∈ contourLevel g, fderiv ℝ g z ≠ 0) :
    (contourComponents g).Finite := by
  let : LocallyConnectedSpace (contourLevel g) := contourLevel_locallyConnected hg hr
  let : CompactSpace (contourLevel g) := isCompact_iff_compactSpace.mp hcompact
  obtain ⟨s, hs⟩  := H1I2.finite_components_meeting_compact (isCompact_univ : IsCompact (univ : Set (contourLevel g)))
  refine (s.finite_toSet.image (fun y : contourLevel g =>
    connectedComponentIn (contourLevel g) y.val)).subset ?_
  rintro C ⟨z, hz, rfl⟩
  obtain ⟨y, hys, hzy⟩ := hs ⟨z, hz⟩ (mem_univ _)
  refine ⟨y, hys, ?_⟩
  change connectedComponentIn (contourLevel g) y.val = connectedComponentIn (contourLevel g) z
  rw [connectedComponentIn_eq_image y.property, connectedComponentIn_eq_image hz,
    hzy]

/-- Each actual connected component of a regular compact interior level is a
smoothly embedded circle. Its isolating open set comes from the regular fiber. -/
theorem contour_component_smooth_circle {g : Disk 2 → ℝ} (hg : ContDiff ℝ ∞ g)
    (hcompact : IsCompact (contourLevel g))
    (hr : ∀ z ∈ contourLevel g, fderiv ℝ g z ≠ 0) (C : contourComponents g) :
    ∃ γ : AddCircle (1 : ℝ) → Disk 2,
      Manifold.IsSmoothEmbedding 𝓘(ℝ, ℝ) 𝓘(ℝ, Disk 2) ∞ γ ∧ range γ = C.val := by
  let L := contourLevel g
  obtain ⟨z, hz, hC⟩ := C.property
  let z₀ : L := ⟨z,hz⟩
  let : LocallyConnectedSpace L := contourLevel_locallyConnected hg hr
  let : CompactSpace L := isCompact_iff_compactSpace.mp hcompact
  have hcc : C.val = Subtype.val '' connectedComponent z₀ :=
    hC.trans (connectedComponentIn_eq_image hz)
  have hcomp : IsCompact C.val := by
    rw [hcc]
    exact (isClosed_connectedComponent (x := z₀)).isCompact.image continuous_subtype_val
  have hconn : IsConnected C.val := by
    rw [hcc]
    exact isConnected_connectedComponent.image _ continuous_subtype_val.continuousOn
  have hop : IsOpen (connectedComponent z₀) := isOpen_connectedComponent
  obtain ⟨V, hV, hv⟩ := (isOpen_induced_iff (f := (Subtype.val : L → Disk 2))).mp hop
  let O := V ∩ ball (0 : Disk 2) 1
  have hO : IsOpen O := hV.inter isOpen_ball
  have heq : {w | w ∈ O ∧ g w = 0} = C.val := by
    rw [hcc]
    ext w
    constructor
    · rintro ⟨⟨hwV, hwb⟩, hwg⟩
      have hL : w ∈ L := ⟨hwb, hwg⟩
      exact ⟨⟨w,hL⟩, hv ▸ hwV, rfl⟩
    · rintro ⟨v, hvC, rfl⟩
      have hvV : v.val ∈ V := show v ∈ Subtype.val ⁻¹' V from hv.symm ▸ hvC
      exact ⟨⟨hvV, v.property.1⟩, v.property.2⟩
  have hreg (w : Disk 2) (hw : w ∈ O) (h : g w = 0) : fderiv ℝ g w ≠ 0 :=
    hr w ⟨hw.2,h⟩
  obtain ⟨γ, hγ, hrange⟩ := exists_circle_embedding_of_isCompact_isConnected_regular_level
    (by simp [Disk]) hO hg.contDiffOn (heq.symm ▸ hcomp) (heq.symm ▸ hconn) hreg
  exact ⟨γ, hγ, hrange.trans heq⟩

theorem contour_components_disjoint (g : Disk 2 → ℝ) :
    Pairwise (fun C C' : contourComponents g => Disjoint C.val C'.val) := by
  intro C C' hne
  obtain ⟨x, hx, hc⟩ := C.property
  obtain ⟨y, hy, hc'⟩ := C'.property
  apply disjoint_left.mpr
  intro z hz hz'
  rw [hc, connectedComponentIn_eq_image hx] at hz
  rw [hc', connectedComponentIn_eq_image hy] at hz'
  obtain ⟨z₁, hz₁, he₁⟩ := hz
  obtain ⟨z₂, hz₂, he₂⟩ := hz'
  have hzz : z₁ = z₂ := Subtype.ext (he₁.trans he₂.symm)
  subst z₂
  apply hne
  apply Subtype.ext
  rw [hc, connectedComponentIn_eq_image hx, hc', connectedComponentIn_eq_image hy]
  exact congrArg (Set.image Subtype.val) ((connectedComponent_eq hz₁).trans (connectedComponent_eq hz₂).symm)

end Poincare4D.H1.Handle.I5X
