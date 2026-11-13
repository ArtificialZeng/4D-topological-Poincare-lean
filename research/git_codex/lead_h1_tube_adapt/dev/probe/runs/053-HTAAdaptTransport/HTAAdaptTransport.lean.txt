import HTAAdaptNeighborhood

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology TopologicalSpace Metric
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.H1.Handle
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport DifferentialGeometry.Manifold

def htaNormalScale {k : ℕ} (e : ℝ) (w : MS k) : MS k := (w.1, e • w.2)

theorem htaNormalScale_domain {k : ℕ} (p : Placement) {e : ℝ} (he : 0 < e) (w : MS k) :
    htaNormalScale e w ∈ modelDomain p k ↔ w ∈ modelDomain p k := by
  cases p with
  | interior => simp [modelDomain]
  | half s =>
    change 0 ≤ fc (e • w.2) ↔ 0 ≤ fc w.2
    rw [hta_fc_smul, mul_nonneg_iff_of_pos_left he]
  | mixed s => rfl

theorem htaNormalScale_face {k : ℕ} (p : Placement) {e : ℝ} (he : 0 < e) (w : MS k) :
    htaNormalScale e w ∈ modelFace p k ↔ w ∈ modelFace p k := by
  cases p with
  | interior => simp [modelFace]
  | half s =>
    change fc (e • w.2) = 0 ↔ fc w.2 = 0
    rw [hta_fc_smul, mul_eq_zero]
    simp [he.ne']
  | mixed s => rfl

theorem htaNormalScale_open {k : ℕ} (p : Placement) {e : ℝ} (he : 0 < e) (he1 : e ≤ 1)
    {w : MS k} (hw : w ∈ modelOpen p k) : htaNormalScale e w ∈ modelOpen p k := by
  refine ⟨(htaNormalScale_domain p he w).mpr hw.1, hw.2.1, ?_⟩
  change ‖e • w.2‖ < 40
  rw [hta_norm_smul he]
  exact (mul_le_mul_of_nonneg_right he1 (norm_nonneg _)).trans_lt (by simpa using hw.2.2)

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

variable {X : Set (W U)} {N : NeatFrontier U X} {S : HandleSiteR2 X N .attach}
  {G : Set (W U)} (T : HAUnadaptedTube S G)

theorem hta_normal_image_open {e : ℝ} (he : 0 < e) (he1 : e ≤ 1) :
    IsOpen ((T.tube ∘ htaNormalScale e) '' modelOpen S.placement S.k) := by
  let B : Set (MS S.k) := {u | ‖u.2‖ < e * 40}
  have hB : IsOpen B := isOpen_lt continuous_snd.norm continuous_const
  have heq : (T.tube ∘ htaNormalScale e) '' modelOpen S.placement S.k =
      (T.tube '' modelOpen S.placement S.k) ∩ T.inv ⁻¹' B := by
    ext y
    constructor
    · rintro ⟨w, hw, rfl⟩
      have hsw := htaNormalScale_open S.placement he he1 hw
      refine ⟨⟨htaNormalScale e w, hsw, rfl⟩, ?_⟩
      change T.inv (T.tube (htaNormalScale e w)) ∈ B
      rw [T.left_inv _ (hta_modelOpen_subset _ _ hsw)]
      change ‖e • w.2‖ < e * 40
      rw [hta_norm_smul he]
      exact mul_lt_mul_of_pos_left hw.2.2 he
    · rintro ⟨⟨w, hw, rfl⟩, hb⟩
      change T.inv (T.tube w) ∈ B at hb
      rw [T.left_inv _ (hta_modelOpen_subset _ _ hw)] at hb
      change ‖w.2‖ < e * 40 at hb
      let v : MS S.k := (w.1, e⁻¹ • w.2)
      have hv : htaNormalScale e v = w := by
        dsimp [htaNormalScale, v]
        simp [smul_inv_smul₀ he.ne']
      have hd : v ∈ modelDomain S.placement S.k := by
        apply (htaNormalScale_domain S.placement he v).mp
        rw [hv]
        exact hw.1
      have hn : ‖v.2‖ < 40 := by
        apply (mul_lt_mul_iff_right₀ he).mp
        have hh : e * ‖v.2‖ = ‖w.2‖ := by
          dsimp [v]
          rw [hta_norm_smul (inv_pos.mpr he)]
          rw [← mul_assoc, mul_inv_cancel₀ he.ne', one_mul]
        rwa [hh]
      exact ⟨v, ⟨hd, hw.2.1, hn⟩, by change T.tube (htaNormalScale e v) = T.tube w; rw [hv]⟩
  rw [heq]
  exact T.inv_smooth.continuousOn.isOpen_inter_preimage T.isOpen_image hB

/-- Assembly of every local-tube field after a smooth ambient correction. -/
def hta_adaptTransport (H : W U ≃ₜ W U)
    (hH : ContMDiff nativeModel nativeModel ∞ H)
    (hHi : ContMDiff nativeModel nativeModel ∞ H.symm)
    (hcore : ∀ x ∈ coreDom S.placement S.k, H (S.core x) = S.core x)
    (hside : ∀ s, MapsTo H (sideSet U s) (sideSet U s))
    (hinterior : MapsTo H (interiorStratum U) (interiorStratum U))
    (hG : MapsTo H G G) {e : ℝ} (he : 0 < e) (he1 : e ≤ 1)
    (hadapt : ∀ x ∈ attachArc S.placement S.k, ∀ z : Disk (5 - S.k),
      (x, z) ∈ modelRegion S.placement S.k → H (T.tube (x, e • z)) ∈ frontier X) :
    HTLocalTube S G := by
  have hscale : ContMDiff 𝓘(ℝ, MS S.k) 𝓘(ℝ, MS S.k) ∞ (htaNormalScale e) :=
    contMDiff_iff_contDiff.mpr (contDiff_fst.prodMk (contDiff_snd.const_smul e))
  have hscalei : ContMDiff 𝓘(ℝ, MS S.k) 𝓘(ℝ, MS S.k) ∞ (htaNormalScale e⁻¹) :=
    contMDiff_iff_contDiff.mpr (contDiff_fst.prodMk (contDiff_snd.const_smul e⁻¹))
  let f : MS S.k → W U := fun w => H (T.tube (htaNormalScale e w))
  have hmap : MapsTo H.symm (f '' modelOpen S.placement S.k)
      (T.tube '' modelOpen S.placement S.k) := by
    rintro y ⟨w, hw, rfl⟩
    change H.symm (H (T.tube (htaNormalScale e w))) ∈ _
    rw [H.symm_apply_apply]
    exact ⟨_, htaNormalScale_open _ he he1 hw, rfl⟩
  refine {
    tube := f
    smooth := hH.comp_contMDiffOn (T.smooth.comp hscale.contMDiffOn
      (fun _ hw => hta_normalScale_region he he1 hw))
    isOpen_image := ?_
    inv := fun y => htaNormalScale e⁻¹ (T.inv (H.symm y))
    inv_smooth := hscalei.comp_contMDiffOn (T.inv_smooth.comp hHi.contMDiffOn hmap)
    left_inv := ?_
    core := ?_
    face := ?_
    off_face := ?_
    in_V := ?_
    adapted := hadapt }
  · have himg : f '' modelOpen S.placement S.k =
        H '' ((T.tube ∘ htaNormalScale e) '' modelOpen S.placement S.k) := by
      rw [image_image]
      rfl
    rw [himg]
    exact H.isOpen_image.mpr (hta_normal_image_open T he he1)
  · intro w hw
    change htaNormalScale e⁻¹ (T.inv (H.symm (H (T.tube (htaNormalScale e w))))) = w
    rw [H.symm_apply_apply]
    rw [T.left_inv (htaNormalScale e w) (hta_normalScale_region he he1 hw)]
    dsimp [htaNormalScale]
    simp [inv_smul_smul₀ he.ne']
  · intro x hx
    change H (T.tube (x, e • (0 : Disk (5 - S.k)))) = S.core x
    rw [smul_zero, T.core x hx, hcore x hx]
  · intro s hp
    rintro y ⟨w, hw, rfl⟩
    exact hside s (T.face s hp ⟨htaNormalScale e w,
      ⟨hta_normalScale_region he he1 hw.1, (htaNormalScale_face _ he w).mpr hw.2⟩, rfl⟩)
  · rintro y ⟨w, hw, rfl⟩
    exact hinterior (T.off_face ⟨htaNormalScale e w,
      ⟨hta_normalScale_region he he1 hw.1, fun h => hw.2 ((htaNormalScale_face _ he w).mp h)⟩, rfl⟩)
  · rintro y ⟨w, hw, rfl⟩
    exact hG (T.in_V ⟨htaNormalScale e w, hta_normalScale_region he he1 hw, rfl⟩)

end Poincare4D.H1.Handle
