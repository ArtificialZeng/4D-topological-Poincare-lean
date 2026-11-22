import I5CStatements
import H1I2FiniteComponents

/-!
# §10 H1 Improvement 5 (`I5C`) — Unconditional finiteness of `interiorMeetComps` (Half of Risk #2)

Proves COMPLETELY UNCONDITIONALLY (no open hypotheses):
* `interiorMeet_isCompact`: by radial transversality on `sphere 0 1` + Rolle's theorem,
  `interiorMeet X D` is bounded away from `sphere 0 1` and hence compact.
* `interiorMeet_locallyConnectedSpace`: by the explicit 2×2 regular coordinate chart
  `(g, L⊥)` (`HasStrictFDerivAt.toOpenPartialHomeomorph`), `interiorMeet X D` is locally connected.
* `interiorMeetComps_finite`: `(interiorMeetComps X D).Finite`.
* `innermostDiskPeelingLeaf_of_subdisk`: reduces Risk #2 (`InnermostDiskPeelingLeaf U`) to the
  smaller frozen statement `InnermostSubdiskLeaf U` (pure 2D Schoenflies sub-disk extraction).
-/
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.H1.Handle.I5C
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport H1I2

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

/-! ## Compactness of `interiorMeet X D` via Rolle's theorem on radial rays -/

theorem interiorMeet_isCompact {X B : Set (W U)} {N : NeatFrontier U X}
    (D : TransverseInteriorDisk X N B) : IsCompact (interiorMeet X D) := by
  let g : Disk 2 → ℝ := N.ρ ∘ D.map
  have hg : ContDiff ℝ ∞ g := contMDiff_iff_contDiff.mp (N.smooth.comp D.smooth)
  have hφ_cont : Continuous (fun w : Disk 2 => fderiv ℝ g w w) :=
    isBoundedBilinearMap_apply.continuous.comp ((hg.continuous_fderiv (by simp)).prodMk continuous_id)
  have hopen : IsOpen {w : Disk 2 | fderiv ℝ g w w ≠ 0} :=
    isOpen_ne_fun hφ_cont continuous_const
  obtain ⟨δ, hδpos, hthick⟩ := (isCompact_sphere (0 : Disk 2) 1).exists_thickening_subset_open
    hopen (fun z hz => D.transverse_boundary z hz)
  let r₀ : ℝ := max (1 / 2) (1 - δ / 2)
  have hr₀_pos : 0 < r₀ := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hr₀_lt : r₀ < 1 := max_lt (by norm_num) (by linarith)
  have hsub : interiorMeet X D ⊆ closedBall (0 : Disk 2) r₀ := by
    intro w hw
    rw [mem_closedBall_zero_iff]
    by_contra hgt
    push Not at hgt
    have hw_norm_lt : ‖w‖ < 1 := mem_ball_zero_iff.mp hw.1
    have hw_norm_pos : 0 < ‖w‖ := hr₀_pos.trans hgt
    let u : Disk 2 := ‖w‖⁻¹ • w
    have hu_norm : ‖u‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hw_norm_pos.le),
        inv_mul_cancel₀ (ne_of_gt hw_norm_pos)]
    have hu_sph : u ∈ sphere (0 : Disk 2) 1 := by simp [hu_norm]
    let ψ : ℝ → ℝ := fun t => g (t • u)
    have hψ_deriv : ∀ t : ℝ, HasDerivAt ψ (fderiv ℝ g (t • u) u) t := fun t => by
      have hlin : HasDerivAt (fun s : ℝ => s • u) u t := by
        simpa only [one_smul, id_eq] using (hasDerivAt_id t).smul_const u
      exact ((hg.differentiable (by simp)) (t • u)).hasFDerivAt.comp_hasDerivAt t hlin
    have hψ_r : ψ ‖w‖ = N.c := by
      have hru : ‖w‖ • u = w := smul_inv_smul₀ (ne_of_gt hw_norm_pos) w
      change g (‖w‖ • u) = N.c
      rw [hru]
      exact (Set.ext_iff.mp (neat_frontier_eq N) (D.map w)).mp hw.2
    have hψ_1 : ψ 1 = N.c := by
      change g ((1 : ℝ) • u) = N.c
      rw [one_smul]
      exact (Set.ext_iff.mp (neat_frontier_eq N) (D.map u)).mp (D.boundary_frontier ⟨u, hu_sph, rfl⟩)
    obtain ⟨t, ⟨ht_lo, ht_hi⟩, ht_zero⟩ := exists_hasDerivAt_eq_zero hw_norm_lt
      (fun s _ => (hψ_deriv s).continuousAt.continuousWithinAt)
      (hψ_r.trans hψ_1.symm) (fun s _ => hψ_deriv s)
    have ht_pos : 0 < t := hw_norm_pos.trans ht_lo
    have htu_thick : t • u ∈ thickening δ (sphere (0 : Disk 2) 1) := by
      rw [mem_thickening_iff]
      refine ⟨u, hu_sph, ?_⟩
      rw [dist_eq_norm, show t • u - u = (t - 1) • u by rw [sub_smul, one_smul],
        norm_smul, hu_norm, mul_one, Real.norm_of_nonpos (by linarith)]
      have : 1 - δ / 2 ≤ r₀ := le_max_right _ _
      linarith
    have hne : fderiv ℝ g (t • u) (t • u) ≠ 0 := hthick htu_thick
    rw [map_smul, smul_eq_mul, ht_zero, mul_zero] at hne
    exact hne rfl
  have hclosed : IsClosed (closedBall (0 : Disk 2) r₀ ∩ g ⁻¹' {N.c}) :=
    isClosed_closedBall.inter (isClosed_singleton.preimage hg.continuous)
  have heq : interiorMeet X D = closedBall (0 : Disk 2) r₀ ∩ g ⁻¹' {N.c} := by
    ext w
    constructor
    · intro hw
      exact ⟨hsub hw, (Set.ext_iff.mp (neat_frontier_eq N) (D.map w)).mp hw.2⟩
    · rintro ⟨hwr, hgw⟩
      have hwb : w ∈ ball (0 : Disk 2) 1 :=
        mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp hwr).trans_lt hr₀_lt)
      exact ⟨hwb, (Set.ext_iff.mp (neat_frontier_eq N) (D.map w)).mpr hgw⟩
  rw [heq]
  exact (isCompact_closedBall (0 : Disk 2) r₀).of_isClosed_subset hclosed inter_subset_left

/-! ## Local connectedness of `interiorMeet X D` via explicit 2×2 regular chart -/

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

theorem interiorMeet_locallyConnectedSpace {X B : Set (W U)} {N : NeatFrontier U X}
    (D : TransverseInteriorDisk X N B) : LocallyConnectedSpace (interiorMeet X D) := by
  let g : Disk 2 → ℝ := N.ρ ∘ D.map
  have hg : ContDiff ℝ ∞ g := contMDiff_iff_contDiff.mp (N.smooth.comp D.smooth)
  rw [locallyConnectedSpace_iff_connected_subsets]
  intro z₀ U₀ hU₀
  rw [nhds_induced, Filter.mem_comap] at hU₀
  obtain ⟨W₀, hW₀, hW₀sub⟩ := hU₀
  obtain ⟨W, hWsub₀, hWopen, hz₀W⟩ := _root_.mem_nhds_iff.mp hW₀
  have hWsub : (Subtype.val ⁻¹' W : Set (interiorMeet X D)) ⊆ U₀ :=
    (preimage_mono hWsub₀).trans hW₀sub
  let L := fderiv ℝ g z₀.val
  have hLne : L ≠ 0 := D.transverse_level z₀.val (ball_subset_closedBall z₀.property.1) z₀.property.2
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
  have hgz₀ : g z₀.val = N.c := (Set.ext_iff.mp (neat_frontier_eq N) (D.map z₀.val)).mp z₀.property.2
  obtain ⟨δ, hδpos, hbox⟩ := Metric.isOpen_iff.mp hImgOpen (Φ z₀.val) hΦz₀
  let Bbox : Set (ℝ × ℝ) := Ioo (N.c - δ / 2) (N.c + δ / 2) ×ˢ Ioo (L₂ z₀.val - δ / 2) (L₂ z₀.val + δ / 2)
  have hBbox_sub : Bbox ⊆ Φ '' W₁ := by
    rintro ⟨a, b⟩ ⟨ha, hb⟩
    apply hbox
    rw [mem_ball, Prod.dist_eq, max_lt_iff]
    change |a - g z₀.val| < δ ∧ |b - L₂ z₀.val| < δ
    rw [hgz₀]
    exact ⟨abs_lt.mpr ⟨by linarith [ha.1], by linarith [ha.2]⟩,
      abs_lt.mpr ⟨by linarith [hb.1], by linarith [hb.2]⟩⟩
  let seg : Set (ℝ × ℝ) := {N.c} ×ˢ Ioo (L₂ z₀.val - δ / 2) (L₂ z₀.val + δ / 2)
  have hseg_sub : seg ⊆ Bbox := fun p hp => by
    have hp1 : p.1 = N.c := hp.1
    exact ⟨⟨by linarith, by linarith⟩, hp.2⟩
  let V_sub : Set (interiorMeet X D) := Subtype.val ⁻¹' (Φ.symm '' seg)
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
    have hpre_eq : (Subtype.val ⁻¹' (Φ.symm '' Bbox) : Set (interiorMeet X D)) = V_sub := by
      ext z
      simp only [mem_preimage, V_sub]
      constructor
      · rintro ⟨p, hp, hzp⟩
        refine ⟨p, ⟨?_, hp.2⟩, hzp⟩
        have hp_t : p ∈ Φ.target := by
          obtain ⟨w, hw, hwp⟩ := hBbox_sub hp
          rw [← hwp]; exact Φ.map_source hw.2
        have hΦz : Φ z.val = p := by rw [← hzp, Φ.right_inv hp_t]
        have hgz : g z.val = N.c := (Set.ext_iff.mp (neat_frontier_eq N) (D.map z.val)).mp z.property.2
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
    have himg_sub : Φ.symm '' seg ⊆ interiorMeet X D := by
      rintro y ⟨p, hp, rfl⟩
      obtain ⟨w, hwW₁, hwp⟩ := hBbox_sub (hseg_sub hp)
      rw [show Φ.symm p = w by rw [← hwp, Φ.left_inv hwW₁.2]]
      exact ⟨hwW₁.1.2, (Set.ext_iff.mp (neat_frontier_eq N) (D.map w)).mpr
        ((congrArg Prod.fst hwp).trans hp.1)⟩
    have hV_img : (Subtype.val : interiorMeet X D → Disk 2) '' V_sub = Φ.symm '' seg := by
      rw [Subtype.image_preimage_coe, inter_eq_right.mpr himg_sub]
    exact (Topology.IsInducing.subtypeVal.isPreconnected_image).mp
      (hV_img.symm ▸ himg_conn.isPreconnected)
  · -- V_sub ⊆ U₀
    intro z hz
    obtain ⟨p, hp, hzp⟩ := hz
    obtain ⟨w, hwW₁, hwp⟩ := hBbox_sub (hseg_sub hp)
    have hzw : w = z.val := by rw [← hzp, ← hwp, Φ.left_inv hwW₁.2]
    apply hWsub; change z.val ∈ W; rw [← hzw]; exact hwW₁.1.1

theorem interiorMeetComps_finite {X B : Set (W U)} {N : NeatFrontier U X}
    (D : TransverseInteriorDisk X N B) : (interiorMeetComps X D).Finite := by
  let : LocallyConnectedSpace (interiorMeet X D) := interiorMeet_locallyConnectedSpace D
  have hK : IsCompact (univ : Set (interiorMeet X D)) :=
    isCompact_iff_isCompact_univ.mp (interiorMeet_isCompact D)
  obtain ⟨s, hs⟩ := finite_components_meeting_compact hK
  refine (s.finite_toSet.image (fun y : interiorMeet X D =>
    connectedComponentIn (interiorMeet X D) y.val)).subset ?_
  rintro C ⟨z, hz, rfl⟩
  obtain ⟨y, hys, hzy⟩ := hs ⟨z, hz⟩ (mem_univ _)
  refine ⟨y, hys, ?_⟩
  change connectedComponentIn (interiorMeet X D) y.val = connectedComponentIn (interiorMeet X D) z
  rw [connectedComponentIn_eq_image y.property, connectedComponentIn_eq_image hz, hzy]

/-! ## Smaller frozen sub-leaf for Risk #2 and compiled reduction -/

variable (U) in
/-- **Smaller frozen sub-leaf L4' (2D smooth Schoenflies sub-disk extraction)**:
given a nonempty `interiorMeet X D`, extract one innermost smooth sub-disk with opposite-side collar. -/
def InnermostSubdiskLeaf : Prop :=
  ∀ (X : Set (W U)) (N : NeatFrontier U X) (B : Set (W U)) (D : TransverseInteriorDisk X N B),
    (interiorMeet X D).Nonempty →
      ∃ (mode : Mode) (e : Disk 2 → Disk 2) (V : Set (Disk 2)),
        ContMDiff 𝓘(ℝ, Disk 2) 𝓘(ℝ, Disk 2) ∞ e ∧
        InjOn e (closedBall 0 1) ∧
        (∀ z ∈ closedBall (0 : Disk 2) 1, Injective (fderiv ℝ e z)) ∧
        e '' closedBall 0 1 ⊆ ball 0 1 ∧
        IsOpen V ∧ V ⊆ ball 0 1 ∧ e '' closedBall 0 1 ⊆ V ∧
        e '' sphere 0 1 ⊆ interiorMeet X D ∧
        D.map '' (e '' ball 0 1) ⊆ coreSide X mode ∧
        (∀ z ∈ sphere (0 : Disk 2) 1, Transverse mode (N.ρ ∘ D.map ∘ e) z) ∧
        D.map '' (V \ e '' closedBall 0 1) ⊆ oppositeSide X mode

/-- **Compiled Reduction of Risk #2**: `InnermostDiskPeelingLeaf U` reduces to `InnermostSubdiskLeaf U`,
with component finiteness proved unconditionally. -/
theorem innermostDiskPeelingLeaf_of_subdisk (h : InnermostSubdiskLeaf U) :
    InnermostDiskPeelingLeaf U :=
  fun X N B D => ⟨interiorMeetComps_finite D, h X N B D⟩

end Poincare4D.H1.Handle.I5C
