import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmSep_ExteriorTorus4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmSep_AsymBalance4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmL4Disk_PushDownAndKinks4D
import Submission.P4D.Poincare4DModern.Core.BKKPR17_18PushDownAndTube4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16GlobalProp16Unconditional4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Exterior Meridian-Contraction Balanced Tubing & `±1` Self-Intersection Balancing
(`OAI_SwarmSep_ExteriorSphere4D`)

Pure `SmoothCap4D`-only tubing engine (zero `CInfFramedSphere` / `π₂(M)` null-fill required!)
combining an embedded meridional disc `D_merid : SmoothCap4D b_merid` and a balanced contraction
cap `D_contr : SmoothCap4D b_merid` (`discSelfInterSignSum = 0`):

1. **Part 1 — 2D Circle Inversion, `flipU` Cap Reparametrization, & `GL⁺(2, ℝ)` Path**:
   - `circleInv2D u = (‖u‖ ^ 2)⁻¹ • u` (smooth involution on `Euc2 \ {0}` with negative Jacobian).
   - `SmoothCap4D.flipU` (`(u, v) ↦ (flipEuc2 fb u, v)`), preserving `discSelfInterSignSum`.
   - `SmoothCap4D.radZoom_signSum` (preserving `discSelfInterSignSum` under `radZoom`).
2. **Part 2 — Punctured-Meridian + Contraction Cap Glue (`exists_punctured_merid_contr_cap_ST`)**:
   Glues `D_contr` onto `D_merid \ B(0, ρ₀)` along `b_merid` via `glueSmooth4DAlongSeamWithInner_injOn`
   using `circleInv2D`, producing a smooth regular immersion `F_cap` on `{‖u‖ < 9/8, ‖w‖ < 1}`
   whose outer annulus matches `D_merid` inverted across `∂B(0, ρ₀)` and whose core double points
   live strictly in `{‖u‖ < ρ₀ / 2}` (exact copy of `D_contr`, balanced!).
3. **Part 3 — Bounded Smooth 3-Zone Disc-into-Cap Tubing (`bounded_smooth_tube_disc_into_cap`)**:
   Adapts `bounded_smooth_tube_disc_into_sphere` directly to `F_cap`, yielding a regular
   `CInfFramedDisc b` with exact 3-zone core and framing containment.
4. **Part 4 — Guiding-Arc Tubing (`disc_tube_along_guiding_arc_into_cap_4d`), Crossing Elimination
   (`exists_cap_eliminate_crossing_via_merid_ST`), & `±1` Self-Inter Balancing
   (`exists_cap_shift_selfInter_via_merid_ST`)**.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop Poincare4DModern.Outer
open scoped Topology Manifold ContDiff BigOperators

/-! ## Part 1 — 2D Circle Inversion, `flipU`, `radZoom_signSum`, & `GL⁺(2, ℝ)` Path -/

section ExtSphereHelpers

/-- 2D Euclidean circle inversion `u ↦ (‖u‖ ^ 2)⁻¹ • u` on `Euc2 \ {0}`. -/
def circleInv2D (u : Euc2) : Euc2 :=
  (‖u‖ ^ 2)⁻¹ • u

lemma circleInv2D_norm {u : Euc2} (hu : u ≠ 0) :
    ‖circleInv2D u‖ = ‖u‖⁻¹ := by
  have hpos : 0 < ‖u‖ := norm_pos_iff.mpr hu
  unfold circleInv2D
  rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (sq_pos_of_pos hpos)]
  field_simp [hpos.ne']

lemma circleInv2D_invol {u : Euc2} (hu : u ≠ 0) :
    circleInv2D (circleInv2D u) = u := by
  have hpos : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have hne : circleInv2D u ≠ 0 := norm_pos_iff.mp (by rw [circleInv2D_norm hu]; positivity)
  unfold circleInv2D
  rw [show ‖(‖u‖ ^ 2)⁻¹ • u‖ = ‖u‖⁻¹ from circleInv2D_norm hu, inv_pow, inv_inv, smul_smul,
    mul_inv_cancel₀ (sq_pos_of_pos hpos).ne', one_smul]

lemma circleInv2D_eq_self_of_norm_one {u : Euc2} (hu : ‖u‖ = 1) :
    circleInv2D u = u := by
  simp [circleInv2D, hu]

lemma circleInv2D_ne_zero {u : Euc2} (hu : u ≠ 0) : circleInv2D u ≠ 0 :=
  norm_pos_iff.mp (by rw [circleInv2D_norm hu]; exact inv_pos.mpr (norm_pos_iff.mpr hu))

lemma contDiffOn_circleInv2D : ContDiffOn ℝ ∞ circleInv2D {u : Euc2 | u ≠ 0} := by
  have hsq : ContDiff ℝ ∞ (fun u : Euc2 => ‖u‖ ^ 2) := by
    have heq : (fun u : Euc2 => ‖u‖ ^ 2) = fun u => u 0 ^ 2 + u 1 ^ 2 := by
      funext u; rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
    rw [heq]
    exact ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.pow 2).add
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.pow 2)
  have hinv : ContDiffOn ℝ ∞ (fun u : Euc2 => (‖u‖ ^ 2)⁻¹) {u : Euc2 | u ≠ 0} :=
    hsq.contDiffOn.inv fun u hu => (sq_pos_of_pos (norm_pos_iff.mpr hu)).ne'
  exact hinv.smul contDiffOn_id

lemma bijective_fderiv_circleInv2D {u : Euc2} (hu : u ≠ 0) :
    Function.Bijective (fderiv ℝ circleInv2D u) := by
  have hO : IsOpen {x : Euc2 | x ≠ 0} := isOpen_ne
  have hd1 : DifferentiableAt ℝ circleInv2D u :=
    (contDiffOn_circleInv2D.contDiffAt (hO.mem_nhds hu)).differentiableAt (by simp)
  have hd2 : DifferentiableAt ℝ circleInv2D (circleInv2D u) :=
    (contDiffOn_circleInv2D.contDiffAt (hO.mem_nhds (circleInv2D_ne_zero hu))).differentiableAt (by simp)
  have hev : (circleInv2D ∘ circleInv2D) =ᶠ[𝓝 u] id := by
    filter_upwards [hO.mem_nhds hu] with x hx
    exact circleInv2D_invol hx
  have hchain : (fderiv ℝ circleInv2D (circleInv2D u)).comp (fderiv ℝ circleInv2D u) =
      ContinuousLinearMap.id ℝ Euc2 := by
    rw [← fderiv_comp u hd2 hd1, hev.fderiv_eq, fderiv_id]
  have hinj : Function.Injective (fderiv ℝ circleInv2D u) := fun v₁ v₂ hv => by
    have h1 := congrArg (fun L : Euc2 →L[ℝ] Euc2 => L v₁) hchain
    have h2 := congrArg (fun L : Euc2 →L[ℝ] Euc2 => L v₂) hchain
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h1 h2
    rw [← h1, hv, h2]
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩

lemma det_fderiv_circleInv2D_neg {u : Euc2} (hu : u ≠ 0) :
    LinearMap.det (fderiv ℝ circleInv2D u).toLinearMap < 0 := by
  -- Compute exact `fderiv` of `circleInv2D` on `{u ≠ 0}`:
  -- `D(‖x‖⁻² • x)(v) = ‖u‖⁻² • v - 2 ‖u‖⁻⁴ ⟨u, v⟩ • u`, which is `‖u‖⁻²` times reflection across `u⊥`!
  let r2 : ℝ := ‖u‖ ^ 2
  have hr2 : 0 < r2 := sq_pos_of_pos (norm_pos_iff.mpr hu)
  have hsq_eq : (fun x : Euc2 => ‖x‖ ^ 2) = fun x => x 0 ^ 2 + x 1 ^ 2 := by
    funext x; rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
  have hfd_sq : HasFDerivAt (fun x : Euc2 => ‖x‖ ^ 2)
      ((2 * u 0) • (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) +
        (2 * u 1) • (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2))) u := by
    rw [hsq_eq]
    have h0 : HasFDerivAt (fun x : Euc2 => x 0 ^ 2)
        ((2 * u 0) • (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2))) u := by
      simpa [pow_one] using (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.pow 2
    have h1 : HasFDerivAt (fun x : Euc2 => x 1 ^ 2)
        ((2 * u 1) • (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2))) u := by
      simpa [pow_one] using (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt.pow 2
    exact h0.add h1
  have hfd_inv : HasFDerivAt (fun x : Euc2 => (‖x‖ ^ 2)⁻¹)
      ((-(r2 ^ 2)⁻¹) • ((2 * u 0) • (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) +
        (2 * u 1) • (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)))) u := by
    have hinv_d : HasDerivAt (fun t : ℝ => t⁻¹) (-(r2 ^ 2)⁻¹) r2 := by
      simpa [neg_div] using hasDerivAt_inv (x := r2) hr2.ne'
    exact hinv_d.comp_hasFDerivAt u hfd_sq
  have hfd := hfd_inv.smul (hasFDerivAt_id u)
  have hL : ∀ v : Euc2, fderiv ℝ circleInv2D u v =
      WithLp.toLp 2 ![((u 1 ^ 2 - u 0 ^ 2) / r2 ^ 2) * v 0 + ((-2 * u 0 * u 1) / r2 ^ 2) * v 1,
        ((-2 * u 0 * u 1) / r2 ^ 2) * v 0 + ((u 0 ^ 2 - u 1 ^ 2) / r2 ^ 2) * v 1] := by
    intro v
    have hEq := congrArg (fun L : Euc2 →L[ℝ] Euc2 => L v) hfd.fderiv
    have hci_eq : circleInv2D = (fun x : Euc2 => (‖x‖ ^ 2)⁻¹) • id := rfl
    have hr2_val : r2 = u 0 ^ 2 + u 1 ^ 2 := by
      dsimp only [r2]; rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
    have hproj0 : (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) v = v 0 := rfl
    have hproj1 : (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) v = v 1 := rfl
    have h0 : fderiv ℝ circleInv2D u v 0 =
        ((u 1 ^ 2 - u 0 ^ 2) / r2 ^ 2) * v 0 + ((-2 * u 0 * u 1) / r2 ^ 2) * v 1 := by
      rw [hci_eq]
      have h := congrArg (fun w : Euc2 => w 0) hEq
      simp only [add_apply, ContinuousLinearMap.smulRight_apply, smul_apply,
        ContinuousLinearMap.id_apply, hproj0, hproj1, PiLp.add_apply, PiLp.smul_apply,
        smul_eq_mul, id_eq] at h
      rw [h]; dsimp only [r2]; field_simp [hr2.ne']
      have hsq : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := hr2_val
      rw [hsq]; ring
    have h1 : fderiv ℝ circleInv2D u v 1 =
        ((-2 * u 0 * u 1) / r2 ^ 2) * v 0 + ((u 0 ^ 2 - u 1 ^ 2) / r2 ^ 2) * v 1 := by
      rw [hci_eq]
      have h := congrArg (fun w : Euc2 => w 1) hEq
      simp only [add_apply, ContinuousLinearMap.smulRight_apply, smul_apply,
        ContinuousLinearMap.id_apply, hproj0, hproj1, PiLp.add_apply, PiLp.smul_apply,
        smul_eq_mul, id_eq] at h
      rw [h]; dsimp only [r2]; field_simp [hr2.ne']
      have hsq : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := hr2_val
      rw [hsq]; ring
    ext i; fin_cases i
    · exact h0
    · exact h1
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis]
  rw [Matrix.det_fin_two]
  have he0 : ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis 0 : Euc2) = WithLp.toLp 2 ![(1 : ℝ), 0] := by
    ext i; fin_cases i <;> simp
  have he1 : ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis 1 : Euc2) = WithLp.toLp 2 ![(0 : ℝ), 1] := by
    ext i; fin_cases i <;> simp
  simp only [LinearMap.toMatrix_apply, ContinuousLinearMap.coe_coe,
    he0, he1, hL, OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr,
    Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, mul_zero, add_zero, zero_add]
  have hr2_val : r2 = u 0 ^ 2 + u 1 ^ 2 := by
    dsimp only [r2]; rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
  have hdet_eq : ((u 1 ^ 2 - u 0 ^ 2) / r2 ^ 2) * ((u 0 ^ 2 - u 1 ^ 2) / r2 ^ 2) -
      ((-2 * u 0 * u 1) / r2 ^ 2) * ((-2 * u 0 * u 1) / r2 ^ 2) = -(1 / r2 ^ 2) := by
    field_simp [hr2.ne']
    rw [hr2_val]; ring
  rw [hdet_eq]
  have : 0 < 1 / r2 ^ 2 := by positivity
  linarith

/-- Base-coordinate reflection `(u, v) ↦ (flipEuc2 fb u, v)` on `Euc4`. -/
def flipU4 (fb : Bool) (z : Euc4) : Euc4 :=
  euc2ProdToEuc4 (flipEuc2 fb (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2)

def flipU4CLE (fb : Bool) : Euc4 ≃L[ℝ] Euc4 :=
  euc4ProdCLE.trans (((flipEuc2CLE fb).prodCongr (ContinuousLinearEquiv.refl ℝ Euc2)).trans euc4ProdCLE.symm)

lemma flipU4CLE_apply (fb : Bool) (z : Euc4) : flipU4CLE fb z = flipU4 fb z := rfl

lemma flipU4_invol (fb : Bool) (z : Euc4) : flipU4 fb (flipU4 fb z) = z := by
  dsimp only [flipU4]
  rw [euc4ToEuc2Prod_euc2ProdToEuc4, flipEuc2_involutive, euc2ProdToEuc4_euc4ToEuc2Prod]

/-- Base-coordinate reflection on `attachingRegion`. -/
def flipUAttachingCoord (fb : Bool) (p : attachingRegion) : attachingRegion :=
  ⟨(⟨flipEuc2 fb p.1.1.1, by
      rw [mem_closedBall_zero_iff, flipEuc2_norm]; exact mem_closedBall_zero_iff.mp p.1.1.2⟩,
    p.1.2),
   by
     change flipEuc2 fb p.1.1.1 ∈ sphere (0 : Euc2) 1
     rw [mem_sphere_zero_iff_norm, flipEuc2_norm]; exact mem_sphere_zero_iff_norm.mp p.2⟩

lemma flipUAttachingCoord_invol (fb : Bool) (p : attachingRegion) :
    flipUAttachingCoord fb (flipUAttachingCoord fb p) = p := by
  apply Subtype.ext; apply Prod.ext
  · apply Subtype.ext; exact flipEuc2_involutive fb p.1.1.1
  · rfl

lemma isEmbedding_flipUAttachingCoord (fb : Bool) : IsEmbedding (flipUAttachingCoord fb) := by
  have hcont : Continuous (flipUAttachingCoord fb) := by
    refine Continuous.subtype_mk ?_ _
    refine Continuous.prodMk ?_ (continuous_snd.comp continuous_subtype_val)
    exact ((flipEuc2_contDiff fb).continuous.comp
      (continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val))).subtype_mk _
  have : CompactSpace attachingRegion := by
    have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
    exact isCompact_iff_compactSpace.mp
      ((isCompact_sphere (0 : Euc2) 1).isClosed.preimage (continuous_subtype_val.comp continuous_fst)).isCompact
  exact (hcont.isClosedEmbedding (Function.LeftInverse.injective (flipUAttachingCoord_invol fb))).isEmbedding

/-- Base-reflected attaching boundary `b.flipU fb`. -/
def FramedDiskBoundary.flipU
    {M : Type} [MetricSpace M] {K : Set M} (b : FramedDiskBoundary M K) (fb : Bool) :
    FramedDiskBoundary M K where
  map := b.map ∘ flipUAttachingCoord fb
  isEmbedding := b.isEmbedding.comp (isEmbedding_flipUAttachingCoord fb)
  disjoint_obstacle := by
    rw [Set.range_comp]; exact b.disjoint_obstacle.mono_left (Set.image_subset_range _ _)

lemma FramedDiskBoundary.range_flipU
    {M : Type} [MetricSpace M] {K : Set M} (b : FramedDiskBoundary M K) (fb : Bool) :
    Set.range (b.flipU fb).map = Set.range b.map := by
  ext y; constructor
  · rintro ⟨p, rfl⟩; exact ⟨flipUAttachingCoord fb p, rfl⟩
  · rintro ⟨p, rfl⟩; exact ⟨flipUAttachingCoord fb p, by simp [FramedDiskBoundary.flipU, flipUAttachingCoord_invol]⟩

/-- Base-reflected `SmoothCap4D`. -/
def SmoothCap4D.flipU
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K} (C : SmoothCap4D b) (fb : Bool) :
    SmoothCap4D (b.flipU fb) where
  disc :=
    { framing :=
        ⟨fun p => C.disc.extMap (flipU4 fb (handleToEuc4 p)),
         C.disc.contMDiff_extMap.continuous.comp (by
           rw [show (fun p : StandardHandle => flipU4 fb (handleToEuc4 p)) =
             (flipU4CLE fb : Euc4 → Euc4) ∘ handleToEuc4 from funext fun p => (flipU4CLE_apply fb _).symm]
           exact (flipU4CLE fb).continuous.comp isEmbedding_handleToEuc4.continuous)⟩
      agrees_boundary := fun p => by
        change C.disc.extMap (flipU4 fb (handleToEuc4 p.1)) = b.map (flipUAttachingCoord fb p)
        have hEq : flipU4 fb (handleToEuc4 p.1) = handleToEuc4 (flipUAttachingCoord fb p).1 := by
          simp [flipU4, flipUAttachingCoord, handleToEuc4]
        rw [hEq, C.disc.extMap_eq, C.disc.agrees_boundary]
      disjoint_K := by
        rw [Set.disjoint_left]
        rintro _ ⟨p, rfl⟩ hK
        change C.disc.extMap (flipU4 fb (handleToEuc4 p)) ∈ K at hK
        let q : StandardHandle :=
          (⟨flipEuc2 fb p.1.1, by rw [mem_closedBall_zero_iff, flipEuc2_norm]; exact mem_closedBall_zero_iff.mp p.1.2⟩,
           p.2)
        have hEq : C.disc.extMap (flipU4 fb (handleToEuc4 p)) = C.disc.framing q := by
          rw [← C.disc.extMap_eq q]; simp [flipU4, handleToEuc4, q]
        rw [hEq] at hK
        exact Set.disjoint_left.mp C.disc.disjoint_K ⟨q, rfl⟩ hK
      locally_injective := fun p => by
        let q : StandardHandle :=
          (⟨flipEuc2 fb p.1.1, by rw [mem_closedBall_zero_iff, flipEuc2_norm]; exact mem_closedBall_zero_iff.mp p.1.2⟩,
           p.2)
        obtain ⟨U, hU, hInj⟩ := C.disc.locally_injective q
        let hMap : StandardHandle → StandardHandle := fun r =>
          (⟨flipEuc2 fb r.1.1, by rw [mem_closedBall_zero_iff, flipEuc2_norm]; exact mem_closedBall_zero_iff.mp r.1.2⟩,
           r.2)
        have hcont : Continuous hMap :=
          (((flipEuc2_contDiff fb).continuous.comp (continuous_subtype_val.comp continuous_fst)).subtype_mk _).prodMk
            continuous_snd
        refine ⟨hMap ⁻¹' U, hcont.continuousAt.preimage_mem_nhds hU, fun r₁ hr₁ r₂ hr₂ hEq => ?_⟩
        change C.disc.extMap (flipU4 fb (handleToEuc4 r₁)) = C.disc.extMap (flipU4 fb (handleToEuc4 r₂)) at hEq
        have hH : ∀ r : StandardHandle, flipU4 fb (handleToEuc4 r) = handleToEuc4 (hMap r) := fun r => by
          simp [flipU4, handleToEuc4, hMap, euc4ToEuc2Prod_euc2ProdToEuc4]
        have hEq' : C.disc.framing (hMap r₁) = C.disc.framing (hMap r₂) := by
          rw [← C.disc.extMap_eq, ← C.disc.extMap_eq, ← hH r₁, ← hH r₂]
          exact hEq
        have hm := hInj hr₁ hr₂ hEq'
        apply Prod.ext
        · apply Subtype.ext
          have := congrArg (fun x : StandardHandle => flipEuc2 fb x.1.1) hm
          simpa [hMap, flipEuc2_involutive] using this
        · have h2 := congrArg Prod.snd hm
          exact h2
      extMap := C.disc.extMap ∘ flipU4 fb
      contMDiff_extMap := C.disc.contMDiff_extMap.comp (flipU4CLE fb).contDiff.contMDiff
      extMap_eq := fun _ => rfl }
  bij_fderiv := fun p => by
    let q : StandardHandle :=
      (⟨flipEuc2 fb p.1.1, by rw [mem_closedBall_zero_iff, flipEuc2_norm]; exact mem_closedBall_zero_iff.mp p.1.2⟩,
       p.2)
    have hEq : flipU4CLE fb (handleToEuc4 p) = handleToEuc4 q := by simp [flipU4CLE_apply, flipU4, handleToEuc4, q]
    let e := chartAt Euc4 (C.disc.extMap (flipU4 fb (handleToEuc4 p)))
    have hD_diff : DifferentiableAt ℝ (e ∘ C.disc.extMap) (flipU4CLE fb (handleToEuc4 p)) :=
      (contMDiffAt_iff_contDiffAt.mp
        (((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
          (e.open_source.mem_nhds (mem_chart_source Euc4 _))).comp _ C.disc.contMDiff_extMap.contMDiffAt)).differentiableAt (by simp)
    have hc : e ∘ (C.disc.extMap ∘ flipU4 fb) = (e ∘ C.disc.extMap) ∘ flipU4CLE fb := rfl
    change Function.Bijective (fderiv ℝ (e ∘ (C.disc.extMap ∘ flipU4 fb)) (handleToEuc4 p))
    rw [hc, fderiv_comp (handleToEuc4 p) hD_diff (flipU4CLE fb).differentiableAt,
      (flipU4CLE fb).hasFDerivAt.fderiv]
    have hC : Function.Bijective (fderiv ℝ (e ∘ C.disc.extMap) (flipU4CLE fb (handleToEuc4 p))) := by
      have he_eq : e = chartAt Euc4 (C.disc.extMap (handleToEuc4 q)) := by
        dsimp only [e]; rw [← flipU4CLE_apply, hEq]
      rw [he_eq, hEq]; exact C.bij_fderiv q
    exact hC.comp (flipU4CLE fb).bijective
  open_disj_bdy := by
    rw [FramedDiskBoundary.range_flipU, Set.disjoint_left]
    rintro _ ⟨p, hp, rfl⟩ hb
    let q : StandardHandle :=
      (⟨flipEuc2 fb p.1.1, by rw [mem_closedBall_zero_iff, flipEuc2_norm]; exact mem_closedBall_zero_iff.mp p.1.2⟩,
       p.2)
    have hEq : C.disc.extMap (flipU4 fb (handleToEuc4 p)) = C.disc.framing q := by
      rw [← C.disc.extMap_eq q]; simp [flipU4, handleToEuc4, q]
    change C.disc.extMap (flipU4 fb (handleToEuc4 p)) ∈ Set.range b.map at hb
    rw [hEq] at hb
    have hq_open : (q.1 : Euc2) ∈ OpenD2 := by
      rw [OpenD2, mem_ball_zero_iff]; change ‖flipEuc2 fb p.1.1‖ < 1
      rw [flipEuc2_norm]; exact mem_ball_zero_iff.mp hp
    exact Set.disjoint_left.mp C.open_disj_bdy ⟨q, hq_open, rfl⟩ hb

lemma SmoothCap4D.flipU_range_eq
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K} (C : SmoothCap4D b) (fb : Bool) :
    Set.range (C.flipU fb).disc.framing = Set.range C.disc.framing := by
  ext y; constructor
  · rintro ⟨p, rfl⟩
    let q : StandardHandle :=
      (⟨flipEuc2 fb p.1.1, by rw [mem_closedBall_zero_iff, flipEuc2_norm]; exact mem_closedBall_zero_iff.mp p.1.2⟩, p.2)
    exact ⟨q, by change C.disc.framing q = C.disc.extMap (flipU4 fb (handleToEuc4 p)); rw [← C.disc.extMap_eq q]; simp [flipU4, handleToEuc4, q]⟩
  · rintro ⟨q, rfl⟩
    let p : StandardHandle :=
      (⟨flipEuc2 fb q.1.1, by rw [mem_closedBall_zero_iff, flipEuc2_norm]; exact mem_closedBall_zero_iff.mp q.1.2⟩, q.2)
    exact ⟨p, by change C.disc.extMap (flipU4 fb (handleToEuc4 p)) = C.disc.framing q; rw [← C.disc.extMap_eq q]; simp [flipU4, handleToEuc4, p, flipEuc2_involutive]⟩

lemma SmoothCap4D.flipU_open_eq
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K} (C : SmoothCap4D b) (fb : Bool) :
    (C.flipU fb).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} =
      C.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} := by
  ext y; constructor
  · rintro ⟨p, hp, rfl⟩
    let q : StandardHandle :=
      (⟨flipEuc2 fb p.1.1, by rw [mem_closedBall_zero_iff, flipEuc2_norm]; exact mem_closedBall_zero_iff.mp p.1.2⟩, p.2)
    refine ⟨q, ?_, by change C.disc.framing q = C.disc.extMap (flipU4 fb (handleToEuc4 p)); rw [← C.disc.extMap_eq q]; simp [flipU4, handleToEuc4, q]⟩
    change flipEuc2 fb p.1.1 ∈ ball (0 : Euc2) 1
    rw [mem_ball_zero_iff, flipEuc2_norm]; exact mem_ball_zero_iff.mp hp
  · rintro ⟨q, hq, rfl⟩
    let p : StandardHandle :=
      (⟨flipEuc2 fb q.1.1, by rw [mem_closedBall_zero_iff, flipEuc2_norm]; exact mem_closedBall_zero_iff.mp q.1.2⟩, q.2)
    refine ⟨p, ?_, by change C.disc.extMap (flipU4 fb (handleToEuc4 p)) = C.disc.framing q; rw [← C.disc.extMap_eq q]; simp [flipU4, handleToEuc4, p, flipEuc2_involutive]⟩
    change flipEuc2 fb q.1.1 ∈ ball (0 : Euc2) 1
    rw [mem_ball_zero_iff, flipEuc2_norm]; exact mem_ball_zero_iff.mp hq

lemma SmoothCap4D.flipU_core_eq
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K} (C : SmoothCap4D b) (fb : Bool) (u : Euc2) :
    discCoreMap4D (C.flipU fb).disc u = discCoreMap4D C.disc (flipEuc2 fb u) := by
  change C.disc.extMap (flipU4 fb (euc2ProdToEuc4 (u, 0))) = C.disc.extMap (euc2ProdToEuc4 (flipEuc2 fb u, 0))
  simp [flipU4]

lemma det_flipEuc2CLE (fb : Bool) :
    LinearMap.det (flipEuc2CLE fb : Euc2 →L[ℝ] Euc2).toLinearMap = if fb then -1 else 1 := by
  cases fb
  · change LinearMap.det (ContinuousLinearMap.id ℝ Euc2).toLinearMap = 1
    simp
  · rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis, Matrix.det_fin_two]
    have he0 : ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis 0 : Euc2) = WithLp.toLp 2 ![(1 : ℝ), 0] := by
      ext i; fin_cases i <;> simp
    have he1 : ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis 1 : Euc2) = WithLp.toLp 2 ![(0 : ℝ), 1] := by
      ext i; fin_cases i <;> simp
    simp [LinearMap.toMatrix_apply, EuclideanSpace.basisFun_repr, flipEuc2CLE, flipEuc2, he0, he1]

lemma SmoothCap4D.flipU_sign_eq
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (orient : SmoothOrientation4D M) {K : Set M} {b : FramedDiskBoundary M K}
    (C : SmoothCap4D b) (fb : Bool) {u v : Euc2}
    (hEq : discCoreMap4D C.disc (flipEuc2 fb u) = discCoreMap4D C.disc (flipEuc2 fb v)) :
    manifoldTransverseSign4D orient (discCoreMap4D (C.flipU fb).disc) (discCoreMap4D (C.flipU fb).disc) u v =
      manifoldTransverseSign4D orient (discCoreMap4D C.disc) (discCoreMap4D C.disc) (flipEuc2 fb u) (flipEuc2 fb v) := by
  have hcm : discCoreMap4D (C.flipU fb).disc = discCoreMap4D C.disc ∘ (flipEuc2CLE fb : Euc2 → Euc2) := by
    funext x; exact C.flipU_core_eq fb x
  have hC_sm : ContMDiff (𝓘(ℝ, Euc2)) (𝓘(ℝ, Euc4)) ∞ (discCoreMap4D C.disc) :=
    C.disc.contMDiff_extMap.comp (contDiff_euc2ProdToEuc4.comp (contDiff_id.prodMk contDiff_const)).contMDiff
  have hC_diff : ∀ w : Euc2, discCoreMap4D C.disc w = discCoreMap4D C.disc (flipEuc2 fb u) →
      DifferentiableAt ℝ (chartAt Euc4 (discCoreMap4D C.disc (flipEuc2 fb u)) ∘ discCoreMap4D C.disc) w := by
    intro w hw
    let e := chartAt Euc4 (discCoreMap4D C.disc (flipEuc2 fb u))
    have hsrc : discCoreMap4D C.disc w ∈ e.source := by rw [hw]; exact mem_chart_source Euc4 _
    have he : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ e (discCoreMap4D C.disc w) :=
      (contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt (e.open_source.mem_nhds hsrc)
    exact (contMDiffAt_iff_contDiffAt.mp (he.comp w hC_sm.contMDiffAt)).differentiableAt (by simp)
  have hdet_eq : LinearMap.det (fderiv ℝ (flipEuc2CLE fb : Euc2 → Euc2) v).toLinearMap = if fb then -1 else 1 := by
    rw [(flipEuc2CLE fb).hasFDerivAt.fderiv]; exact det_flipEuc2CLE fb
  have hdet_u : LinearMap.det (fderiv ℝ (flipEuc2CLE fb : Euc2 → Euc2) u).toLinearMap = if fb then -1 else 1 := by
    rw [(flipEuc2CLE fb).hasFDerivAt.fderiv]; exact det_flipEuc2CLE fb
  have hdet_ne : (if fb then (-1 : ℝ) else 1) ≠ 0 := by cases fb <;> norm_num
  rw [hcm]
  have h1 := manifoldTransverseSign4D_comp_diffeo_right orient
    (α := discCoreMap4D C.disc ∘ (flipEuc2CLE fb : Euc2 → Euc2))
    (β := discCoreMap4D C.disc) (h := flipEuc2CLE fb) (x := u) (y := v)
    (hC_diff (flipEuc2 fb v) hEq.symm) (flipEuc2CLE fb).differentiableAt (hdet_eq ▸ hdet_ne)
  rw [h1, hdet_eq]
  have h2 := manifoldTransverseSign4D_comp_diffeo_left orient
    (α := discCoreMap4D C.disc) (β := discCoreMap4D C.disc) (h := flipEuc2CLE fb) (x := u) (y := flipEuc2 fb v)
    (hC_diff (flipEuc2 fb u) rfl) (flipEuc2CLE fb).differentiableAt (hdet_u ▸ hdet_ne)
  change (if 0 < (if fb then (-1 : ℝ) else 1) then (1 : ℤ) else -1) *
      manifoldTransverseSign4D orient (discCoreMap4D C.disc ∘ (flipEuc2CLE fb : Euc2 → Euc2))
        (discCoreMap4D C.disc) u (flipEuc2 fb v) = _
  rw [h2, hdet_u]
  cases fb
  · simp [flipEuc2CLE, flipEuc2]
  · simp [flipEuc2CLE, flipEuc2]; norm_num

lemma discSelfInterSignSum_eq_of_equiv
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (orient : SmoothOrientation4D M) {K : Set M}
    {b₁ b₂ : FramedDiskBoundary M K} {D₁ : CInfFramedDisc b₁} {D₂ : CInfFramedDisc b₂}
    (hf : (orderedDPSet4D (discCoreMap4D D₁)).Finite)
    (hg : (orderedDPSet4D (discCoreMap4D D₂)).Finite)
    (e : orderedDPSet4D (discCoreMap4D D₁) ≃ orderedDPSet4D (discCoreMap4D D₂))
    (hsign : ∀ p : orderedDPSet4D (discCoreMap4D D₁),
      manifoldTransverseSign4D orient (discCoreMap4D D₂) (discCoreMap4D D₂) (e p).1.1 (e p).1.2 =
        manifoldTransverseSign4D orient (discCoreMap4D D₁) (discCoreMap4D D₁) p.1.1 p.1.2) :
    discSelfInterSignSum orient D₁ = discSelfInterSignSum orient D₂ := by
  classical
  have h1 : discSelfInterSignSum orient D₁ =
      (∑ p ∈ hf.toFinset, manifoldTransverseSign4D orient
        (discCoreMap4D D₁) (discCoreMap4D D₁) p.1 p.2) / 2 := by
    unfold discSelfInterSignSum selfInterSignSum4D
    rw [show (fun x : Euc2 => D₁.extMap (euc2ProdToEuc4 (x, 0))) = discCoreMap4D D₁ from rfl,
      dite_eq_left_of_eq_true (eq_true hf)]
  have h2 : discSelfInterSignSum orient D₂ =
      (∑ p ∈ hg.toFinset, manifoldTransverseSign4D orient
        (discCoreMap4D D₂) (discCoreMap4D D₂) p.1 p.2) / 2 := by
    unfold discSelfInterSignSum selfInterSignSum4D
    rw [show (fun x : Euc2 => D₂.extMap (euc2ProdToEuc4 (x, 0))) = discCoreMap4D D₂ from rfl,
      dite_eq_left_of_eq_true (eq_true hg)]
  rw [h1, h2]
  congr 1
  refine Finset.sum_bij (fun a ha => (e ⟨a, (hf.mem_toFinset (a := a)).mp ha⟩).val)
    (fun a ha => (hg.mem_toFinset).mpr (e ⟨a, (hf.mem_toFinset (a := a)).mp ha⟩).2)
    (fun a₁ ha₁ a₂ ha₂ h => congrArg Subtype.val (e.injective (Subtype.ext h)))
    (fun b hb => ⟨(e.symm ⟨b, (hg.mem_toFinset (a := b)).mp hb⟩).val,
      (hf.mem_toFinset).mpr (e.symm ⟨b, (hg.mem_toFinset (a := b)).mp hb⟩).2,
      by simp⟩)
    (fun a ha => (hsign ⟨a, (hf.mem_toFinset (a := a)).mp ha⟩).symm)

lemma SmoothCap4D.flipU_signSum
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (orient : SmoothOrientation4D M) {K : Set M} {b : FramedDiskBoundary M K}
    (C : SmoothCap4D b) (fb : Bool)
    (hfin : (orderedDPSet4D (discCoreMap4D C.disc)).Finite) :
    discSelfInterSignSum orient (C.flipU fb).disc = discSelfInterSignSum orient C.disc := by
  let f : Euc2 × Euc2 → Euc2 × Euc2 := fun p => (flipEuc2 fb p.1, flipEuc2 fb p.2)
  have hf_inv : ∀ p, f (f p) = p := fun p => Prod.ext (flipEuc2_involutive fb p.1) (flipEuc2_involutive fb p.2)
  have hf_mem : ∀ p, p ∈ orderedDPSet4D (discCoreMap4D (C.flipU fb).disc) ↔
      f p ∈ orderedDPSet4D (discCoreMap4D C.disc) := fun ⟨u, v⟩ => by
    simp only [orderedDPSet4D, mem_ofPred_eq, mem_closedBall_zero_iff, f, flipEuc2_norm, C.flipU_core_eq]
    constructor
    · rintro ⟨hu, hv, hne, hEq⟩
      exact ⟨hu, hv, fun h => hne (by have := congrArg (flipEuc2 fb) h; rwa [flipEuc2_involutive, flipEuc2_involutive] at this), hEq⟩
    · rintro ⟨hu, hv, hne, hEq⟩
      exact ⟨hu, hv, fun h => hne (by rw [h]), hEq⟩
  have hfin' : (orderedDPSet4D (discCoreMap4D (C.flipU fb).disc)).Finite := by
    have hsub : orderedDPSet4D (discCoreMap4D (C.flipU fb).disc) = f ⁻¹' orderedDPSet4D (discCoreMap4D C.disc) := by
      ext p; exact hf_mem p
    rw [hsub]
    exact hfin.preimage (fun a _ b _ h => by have := congrArg f h; rwa [hf_inv, hf_inv] at this)
  let e : (orderedDPSet4D (discCoreMap4D (C.flipU fb).disc) : Type) ≃
      (orderedDPSet4D (discCoreMap4D C.disc) : Type) :=
    { toFun := fun p => ⟨f p.1, (hf_mem p.1).mp p.2⟩
      invFun := fun q => ⟨f q.1, (hf_mem (f q.1)).mpr (by rw [hf_inv]; exact q.2)⟩
      left_inv := fun p => Subtype.ext (hf_inv p.1)
      right_inv := fun q => Subtype.ext (hf_inv q.1) }
  exact discSelfInterSignSum_eq_of_equiv orient hfin' hfin e fun p =>
    (C.flipU_sign_eq orient fb (by simpa [C.flipU_core_eq] using p.2.2.2.2)).symm

lemma SmoothCap4D.radZoom_signSum
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (orient : SmoothOrientation4D M) {K : Set M} {b : FramedDiskBoundary M K}
    (C : SmoothCap4D b) {a : ℝ} (ha : 1 ≤ a)
    (hfin : (orderedDPSet4D (discCoreMap4D C.disc)).Finite) :
    discSelfInterSignSum orient (C.radZoom ha).disc = discSelfInterSignSum orient C.disc := by
  let f : Euc2 × Euc2 → Euc2 × Euc2 := fun p => (radZoom2D a p.1, radZoom2D a p.2)
  let finv : Euc2 × Euc2 → Euc2 × Euc2 := fun p => (radZoomInv2D a p.1, radZoomInv2D a p.2)
  have hlt_a : ∀ x : Euc2, x ∈ ClosedD2 → (a - 1) * ‖x‖ ^ 2 < a := fun x hx => by
    have h1 : ‖x‖ ≤ 1 := mem_closedBall_zero_iff.mp hx
    have hsq : ‖x‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg x]
    nlinarith [ha, mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hsq)]
  have hf_l : ∀ p, finv (f p) = p := fun p => Prod.ext (radZoom2D_leftInv ha p.1) (radZoom2D_leftInv ha p.2)
  have hf_r : ∀ p : Euc2 × Euc2, p.1 ∈ ClosedD2 → p.2 ∈ ClosedD2 → f (finv p) = p := fun p h1 h2 =>
    Prod.ext (radZoom2D_rightInv ha (hlt_a p.1 h1)) (radZoom2D_rightInv ha (hlt_a p.2 h2))
  have hcore : ∀ x : Euc2, discCoreMap4D (C.radZoom ha).disc x = discCoreMap4D C.disc (radZoom2D a x) := fun x => by
    change C.disc.extMap (euc2ProdToEuc4 (radZoom2D a (euc4ToEuc2Prod (euc2ProdToEuc4 (x, 0))).1,
      (euc4ToEuc2Prod (euc2ProdToEuc4 (x, 0))).2)) = C.disc.extMap (euc2ProdToEuc4 (radZoom2D a x, 0))
    rw [euc4ToEuc2Prod_euc2ProdToEuc4]
  have hf_mem : ∀ p, p ∈ orderedDPSet4D (discCoreMap4D (C.radZoom ha).disc) ↔
      f p ∈ orderedDPSet4D (discCoreMap4D C.disc) := fun ⟨u, v⟩ => by
    simp only [orderedDPSet4D, mem_ofPred_eq, mem_closedBall_zero_iff, f, radZoom2D_norm_le_one_iff ha, hcore]
    constructor
    · rintro ⟨hu, hv, hne, hEq⟩
      exact ⟨hu, hv, fun h => hne (by have := congrArg (radZoomInv2D a) h; rwa [radZoom2D_leftInv ha, radZoom2D_leftInv ha] at this), hEq⟩
    · rintro ⟨hu, hv, hne, hEq⟩
      exact ⟨hu, hv, fun h => hne (by rw [h]), hEq⟩
  have hfin' : (orderedDPSet4D (discCoreMap4D (C.radZoom ha).disc)).Finite := by
    have hsub : orderedDPSet4D (discCoreMap4D (C.radZoom ha).disc) = f ⁻¹' orderedDPSet4D (discCoreMap4D C.disc) := by
      ext p; exact hf_mem p
    rw [hsub]
    exact hfin.preimage (fun x _ y _ h => by have := congrArg finv h; rwa [hf_l, hf_l] at this)
  let e : (orderedDPSet4D (discCoreMap4D (C.radZoom ha).disc) : Type) ≃
      (orderedDPSet4D (discCoreMap4D C.disc) : Type) :=
    { toFun := fun p => ⟨f p.1, (hf_mem p.1).mp p.2⟩
      invFun := fun q => ⟨finv q.1, (hf_mem (finv q.1)).mpr (by rw [hf_r q.1 q.2.1 q.2.2.1]; exact q.2)⟩
      left_inv := fun p => Subtype.ext (hf_l p.1)
      right_inv := fun q => Subtype.ext (hf_r q.1 q.2.1 q.2.2.1) }
  exact fab2_selfInterSignSum_eq_of_signPreserving_equiv orient hfin' hfin e fun p => by
    let u : ClosedD2 := ⟨p.1.1, p.2.1⟩
    let v : ClosedD2 := ⟨p.1.2, p.2.2.1⟩
    have hEq : (C.radZoom ha).disc.core u = (C.radZoom ha).disc.core v := by
      have h1 := (C.radZoom ha).disc.extMap_eq (u, ⟨0, mem_closedBall_self zero_le_one⟩)
      have h2 := (C.radZoom ha).disc.extMap_eq (v, ⟨0, mem_closedBall_self zero_le_one⟩)
      exact h1.symm.trans (p.2.2.2.2.trans h2)
    exact ((C.radZoom_core_props orient ha).2 u v hEq).symm

private lemma extSphere_gl2PosPath_single {a b c d : ℝ} (hdet : 0 < a * d - b * c) :
    ∃ P : ℝ → Euc 2 → Euc 2,
      ContDiff ℝ ∞ (fun q : ℝ × Euc 2 => P q.1 q.2) ∧
      (∀ t, ∃ L : Euc 2 →L[ℝ] Euc 2, ∀ v, P t v = L v) ∧
      (∀ t ≤ 0, ∀ v, P t v = v) ∧
      (∀ t ≥ 1, ∀ v, P t v = WithLp.toLp 2 ![a * v 0 + b * v 1, c * v 0 + d * v 1]) ∧
      (∀ t, Function.Bijective (P t)) :=
  ⟨gl2PosPath a b c d, gl2PosPath_contDiff a b c d, gl2PosPath_linear a b c d,
    fun _ ht v => gl2PosPath_zero_of_nonpos a b c d ht v,
    fun _ ht v => gl2PosPath_one_of_one_le hdet ht v,
    gl2PosPath_bijective hdet⟩

/-- Smooth path in `GL⁺(2, ℝ)` connecting two orientation-preserving `2×2` linear maps. -/
lemma extSphere_gl2PosPath_between
    {L₀ L₁ : Euc 2 →L[ℝ] Euc 2} {a₀ b₀ c₀ d₀ a₁ b₁ c₁ d₁ : ℝ}
    (hdet₀ : 0 < a₀ * d₀ - b₀ * c₀) (hdet₁ : 0 < a₁ * d₁ - b₁ * c₁)
    (hL₀ : ∀ v, L₀ v = WithLp.toLp 2 ![a₀ * v 0 + b₀ * v 1, c₀ * v 0 + d₀ * v 1])
    (hL₁ : ∀ v, L₁ v = WithLp.toLp 2 ![a₁ * v 0 + b₁ * v 1, c₁ * v 0 + d₁ * v 1]) :
    ∃ P_b : ℝ → Euc 2 → Euc 2,
      ContDiff ℝ ∞ (fun q : ℝ × Euc 2 => P_b q.1 q.2) ∧
      (∀ t, ∃ L : Euc 2 →L[ℝ] Euc 2, ∀ v, P_b t v = L v) ∧
      (∀ t ≤ 0, ∀ v, P_b t v = L₀ v) ∧
      (∀ t ≥ 1, ∀ v, P_b t v = L₁ v) ∧
      (∀ t, Function.Bijective (P_b t)) := by
  obtain ⟨P₀, hP₀_cd, hP₀_lin, hP₀_0, hP₀_1, hP₀_bij⟩ := extSphere_gl2PosPath_single hdet₀
  obtain ⟨P₁, hP₁_cd, hP₁_lin, hP₁_0, hP₁_1, hP₁_bij⟩ := extSphere_gl2PosPath_single hdet₁
  refine ⟨fun t v => P₀ (1 - 2 * t) (P₁ (2 * t - 1) v), ?_, ?_, ?_, ?_, ?_⟩
  · have h1 : ContDiff ℝ ∞ (fun q : ℝ × Euc 2 => (1 : ℝ) - 2 * q.1) :=
      contDiff_const.sub (contDiff_const.mul contDiff_fst)
    have h2 : ContDiff ℝ ∞ (fun q : ℝ × Euc 2 => (2 : ℝ) * q.1 - 1) :=
      (contDiff_const.mul contDiff_fst).sub contDiff_const
    exact hP₀_cd.comp (h1.prodMk (hP₁_cd.comp (h2.prodMk contDiff_snd)))
  · intro t
    obtain ⟨M₀, hM₀⟩ := hP₀_lin (1 - 2 * t)
    obtain ⟨M₁, hM₁⟩ := hP₁_lin (2 * t - 1)
    exact ⟨M₀.comp M₁, fun v => by dsimp only; rw [hM₁, hM₀]; rfl⟩
  · intro t ht v
    dsimp only
    rw [hP₁_0 (2 * t - 1) (by linarith only [ht]) v,
      hP₀_1 (1 - 2 * t) (by linarith only [ht]) v, hL₀ v]
  · intro t ht v
    dsimp only
    rw [hP₁_1 (2 * t - 1) (by linarith only [ht]) v,
      hP₀_0 (1 - 2 * t) (by linarith only [ht]) _, hL₁ v]
  · intro t
    exact (hP₀_bij (1 - 2 * t)).comp (hP₁_bij (2 * t - 1))

end ExtSphereHelpers

/-! ## Part 2 — Punctured-Meridian + Contraction Cap Gluing (`exists_punctured_merid_contr_cap_ST`) -/

section PuncturedMeridContrCap

/-- Helper linear involution `(w₀, w₁) ↦ (-w₀, ε_g * w₁)` on `Euc2` (`ε_g ∈ {1, -1}`). -/
def normalTubeSignCLE (ε_g : ℝ) (hε : ε_g = 1 ∨ ε_g = -1) : Euc2 ≃L[ℝ] Euc2 where
  toFun w := WithLp.toLp 2 ![-(w 0), ε_g * w 1]
  invFun w := WithLp.toLp 2 ![-(w 0), ε_g * w 1]
  left_inv w := by ext i; fin_cases i <;> rcases hε with rfl | rfl <;> simp
  right_inv w := by ext i; fin_cases i <;> rcases hε with rfl | rfl <;> simp
  map_add' x y := by ext i; fin_cases i <;> (simp; ring)
  map_smul' c x := by ext i; fin_cases i <;> simp [mul_left_comm]
  continuous_toFun := by
    refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi fun i => ?_)
    fin_cases i
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.neg
    · exact continuous_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous
  continuous_invFun := by
    refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi fun i => ?_)
    fin_cases i
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.neg
    · exact continuous_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous

lemma normalTubeSignCLE_norm {ε_g : ℝ} (hε : ε_g = 1 ∨ ε_g = -1) (w : Euc2) :
    ‖normalTubeSignCLE ε_g hε w‖ = ‖w‖ := by
  have hsq : ‖normalTubeSignCLE ε_g hε w‖ ^ 2 = ‖w‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, sq_abs]
    change (-(w 0)) ^ 2 + (ε_g * w 1) ^ 2 = w 0 ^ 2 + w 1 ^ 2
    rcases hε with rfl | rfl <;> ring
  nlinarith [norm_nonneg (normalTubeSignCLE ε_g hε w), norm_nonneg w]

lemma normalTubeSignCLE_zero {ε_g : ℝ} (hε : ε_g = 1 ∨ ε_g = -1) :
    normalTubeSignCLE ε_g hε 0 = 0 := map_zero _

set_option maxHeartbeats 1600000 in
/-- **Punctured-Meridian + Contraction Cap Gluing (`exists_punctured_merid_contr_cap_ST`)**:
Given:
- `D_merid : SmoothCap4D b_merid` (globally injective on `StandardHandle`),
- `D_contr : SmoothCap4D b_merid` (open interior disjoint from `D_merid`'s open interior,
  transverse, finite, triple-free, balanced `discSelfInterSignSum orient D_contr.disc = 0`),
- `ρ₀ ∈ (0, 1/4]` and `ε_g ∈ {1, -1}`,
- an open seam room `V_seam ⊇ range b_merid.map` disjoint from `K` and from a compact set `A_seam`,

glues `D_contr` (radially zoomed to be collar-injective on `{1/2 ≤ ‖z‖ ≤ 1}`) onto the circle-inverted
punctured meridian `D_merid \ B(0, ρ₀)` along `‖z‖ = 1` via `glueSmooth4DAlongSeamWithInner_injOn`,
then rescales `u = ρ₀ • z` to produce `F_cap : Euc4 → M` on the open cylinder
`U_cap = {y | ‖y.1‖ < 9/8 ∧ ‖y.2‖ < 1}` with exact outer match on `{3/2 * ρ₀ ≤ ‖u‖ < 9/8}`
(matching `D_merid` inverted across `∂B(0, ρ₀)`), exact inner match on `{‖u‖ ≤ (1 - δ_s) * ρ₀}`,
seam collar injectivity, and exact zero-sum self-intersections strictly inside `{‖u‖ < (1/2) * ρ₀}`! -/
theorem exists_punctured_merid_contr_cap_ST
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (orient : SmoothOrientation4D M)
    {K : Set M} {b_merid : FramedDiskBoundary M K}
    (D_merid : SmoothCap4D b_merid)
    (hM_inj_col_core : ∀ p q : StandardHandle,
      (2 / 3 ≤ ‖(p.1 : Euc2)‖ ∨ (p.2 : Euc2) = 0) →
      (2 / 3 ≤ ‖(q.1 : Euc2)‖ ∨ (q.2 : Euc2) = 0) →
      D_merid.disc.framing p = D_merid.disc.framing q → p = q)
    (D_contr : SmoothCap4D b_merid)
    (hC_disj_M : Disjoint (D_contr.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
      (D_merid.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}))
    (hC_transv : ∀ x y : ClosedD2, x ≠ y → D_contr.disc.core x = D_contr.disc.core y →
      manifoldTransverseSign4D orient (discCoreMap4D D_contr.disc) (discCoreMap4D D_contr.disc) x.1 y.1 ≠ 0)
    (hC_fin : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ D_contr.disc.core p.1 = D_contr.disc.core p.2}.Finite)
    (hC_nt : ∀ x y z : ClosedD2, x ≠ y → x ≠ z → y ≠ z →
      D_contr.disc.core x = D_contr.disc.core y → D_contr.disc.core x ≠ D_contr.disc.core z)
    (hC_bal : discSelfInterSignSum orient D_contr.disc = 0)
    {ρ₀ ε_g : ℝ} (hρ₀_pos : 0 < ρ₀) (hρ₀_le : ρ₀ ≤ 1 / 4) (hε_g : ε_g = 1 ∨ ε_g = -1)
    (V_seam : Set M) (hVseam_open : IsOpen V_seam)
    (hVseam_bdy : Set.range b_merid.map ⊆ V_seam) (hVseam_K : Disjoint V_seam K) :
    ∃ (δ_s : ℝ) (F_cap : Euc4 → M) (D_cz : SmoothCap4D b_merid),
      0 < δ_s ∧ δ_s ≤ 1 / 8 ∧
      Set.range D_cz.disc.framing = Set.range D_contr.disc.framing ∧
      Set.range D_cz.disc.core = Set.range D_contr.disc.core ∧
      (∀ p q : StandardHandle, 1 / 2 ≤ ‖(p.1 : Euc2)‖ → D_cz.disc.framing p = D_cz.disc.framing q → p = q) ∧
      (∀ x y : ClosedD2, x ≠ y → D_cz.disc.core x = D_cz.disc.core y →
        ‖(x : Euc2)‖ < 1 / 2 ∧ ‖(y : Euc2)‖ < 1 / 2 ∧
        manifoldTransverseSign4D orient (discCoreMap4D D_cz.disc) (discCoreMap4D D_cz.disc) x.1 y.1 ≠ 0) ∧
      {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ D_cz.disc.core p.1 = D_cz.disc.core p.2}.Finite ∧
      (∀ x y z : ClosedD2, x ≠ y → x ≠ z → y ≠ z →
        D_cz.disc.core x = D_cz.disc.core y → D_cz.disc.core x ≠ D_cz.disc.core z) ∧
      discSelfInterSignSum orient D_cz.disc = 0 ∧
      let U_cap : Set Euc4 := {y : Euc4 | ‖(euc4ToEuc2Prod y).1‖ < 9 / 8 ∧ ‖(euc4ToEuc2Prod y).2‖ < 1}
      ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F_cap U_cap ∧
      (∀ y ∈ U_cap, Function.Bijective (fderiv ℝ (chartAt Euc4 (F_cap y) ∘ F_cap) y)) ∧
      (∀ y ∈ U_cap, ‖(euc4ToEuc2Prod y).1‖ ≤ 1 → F_cap y ∉ K) ∧
      (∀ y : Euc4, ‖(euc4ToEuc2Prod y).1‖ ≤ (1 - δ_s) * ρ₀ → ‖(euc4ToEuc2Prod y).2‖ < 1 →
        F_cap y = D_cz.disc.extMap (euc2ProdToEuc4 (ρ₀⁻¹ • (euc4ToEuc2Prod y).1,
          normalTubeSignCLE ε_g hε_g (euc4ToEuc2Prod y).2))) ∧
      (∀ y : Euc4, (5 / 4 : ℝ) * ρ₀ ≤ ‖(euc4ToEuc2Prod y).1‖ → ‖(euc4ToEuc2Prod y).1‖ < 9 / 8 →
        ‖(euc4ToEuc2Prod y).2‖ < 1 →
        F_cap y = D_merid.disc.extMap (euc2ProdToEuc4 (ρ₀ • circleInv2D (euc4ToEuc2Prod y).1,
          normalTubeSignCLE ε_g hε_g (euc4ToEuc2Prod y).2))) ∧
      (∀ y : Euc4, (1 - δ_s) * ρ₀ ≤ ‖(euc4ToEuc2Prod y).1‖ → ‖(euc4ToEuc2Prod y).1‖ ≤ ρ₀ →
        ‖(euc4ToEuc2Prod y).2‖ ≤ 3 / 4 → F_cap y ∈ V_seam) ∧
      (∀ y : Euc4, ρ₀ ≤ ‖(euc4ToEuc2Prod y).1‖ → ‖(euc4ToEuc2Prod y).1‖ ≤ (5 / 4 : ℝ) * ρ₀ →
        ‖(euc4ToEuc2Prod y).2‖ ≤ 3 / 4 →
        F_cap y ∈ D_merid.disc.framing '' {p : StandardHandle | 2 / 3 ≤ ‖(p.1 : Euc2)‖}) ∧
      Set.InjOn (fun u : Euc2 => F_cap (euc2ProdToEuc4 (u, 0)))
        {u : Euc2 | (1 / 2 : ℝ) * ρ₀ ≤ ‖u‖ ∧ ‖u‖ ≤ 1} ∧
      Disjoint
        (F_cap '' {y : Euc4 | ‖(euc4ToEuc2Prod y).1‖ < (1 / 2 : ℝ) * ρ₀ ∧ ‖(euc4ToEuc2Prod y).2‖ ≤ 3 / 4})
        (F_cap '' {y : Euc4 | (1 / 2 : ℝ) * ρ₀ ≤ ‖(euc4ToEuc2Prod y).1‖ ∧
          ‖(euc4ToEuc2Prod y).1‖ ≤ 1 ∧ ‖(euc4ToEuc2Prod y).2‖ ≤ 3 / 4}) ∧
      (F_cap '' {y : Euc4 | ‖(euc4ToEuc2Prod y).1‖ ≤ 1 ∧ ‖(euc4ToEuc2Prod y).2‖ ≤ 3 / 4} ⊆
        Set.range D_contr.disc.framing ∪ Set.range D_merid.disc.framing ∪ V_seam) := by
  classical
  let _ : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let _ : CompactSpace BoundaryS1 := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  -- Step 1: Radially zoom `D_contr` so it is collar-injective on `{1/2 ≤ ‖z‖ ≤ 1}`!
  obtain ⟨a_z, ha_z, hCz_col, hCz_tr, hCz_fin, hCz_nt⟩ :=
    D_contr.exists_collar_inj_half orient hC_transv hC_fin hC_nt
  let D_cz : SmoothCap4D b_merid := D_contr.radZoom ha_z
  have hCz_rng : Set.range D_cz.disc.framing = Set.range D_contr.disc.framing :=
    D_contr.radZoom_range_eq ha_z
  have hCz_open : D_cz.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} =
      D_contr.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} :=
    D_contr.radZoom_open_eq ha_z
  have hCz_core_rng : Set.range D_cz.disc.core = Set.range D_contr.disc.core := by
    ext y; constructor
    · rintro ⟨u, rfl⟩
      exact ⟨⟨radZoom2D a_z u.1, mem_closedBall_zero_iff.mpr ((radZoom2D_norm_le_one_iff ha_z u.1).mpr
        (mem_closedBall_zero_iff.mp u.2))⟩, rfl⟩
    · rintro ⟨u, rfl⟩
      have hlt_a : (a_z - 1) * ‖(u : Euc2)‖ ^ 2 < a_z := by
        have h1 : ‖(u : Euc2)‖ ≤ 1 := mem_closedBall_zero_iff.mp u.2
        have hsq : ‖(u : Euc2)‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (u : Euc2)]
        nlinarith [ha_z, mul_nonneg (sub_nonneg.mpr ha_z) (sub_nonneg.mpr hsq)]
      refine ⟨⟨radZoomInv2D a_z u.1, mem_closedBall_zero_iff.mpr ?_⟩, ?_⟩
      · rw [← radZoom2D_norm_le_one_iff ha_z, radZoom2D_rightInv ha_z hlt_a]
        exact mem_closedBall_zero_iff.mp u.2
      · change D_cz.disc.framing (⟨radZoomInv2D a_z u.1, _⟩, ⟨0, mem_closedBall_self zero_le_one⟩) = D_contr.disc.core u
        rw [← D_cz.disc.extMap_eq (⟨radZoomInv2D a_z u.1, _⟩, ⟨0, mem_closedBall_self zero_le_one⟩)]
        change D_contr.disc.extMap (euc2ProdToEuc4 (radZoom2D a_z (euc4ToEuc2Prod (euc2ProdToEuc4 (radZoomInv2D a_z u.1, 0))).1,
          (euc4ToEuc2Prod (euc2ProdToEuc4 (radZoomInv2D a_z u.1, 0))).2)) = D_contr.disc.core u
        rw [euc4ToEuc2Prod_euc2ProdToEuc4, radZoom2D_rightInv ha_z hlt_a]
        dsimp only
        exact D_contr.disc.extMap_eq (u, ⟨0, mem_closedBall_self zero_le_one⟩)
  have hCz_dp_lt : ∀ x y : ClosedD2, x ≠ y → D_cz.disc.core x = D_cz.disc.core y →
      ‖(x : Euc2)‖ < 1 / 2 ∧ ‖(y : Euc2)‖ < 1 / 2 := fun x y hxy hEq => by
    constructor
    · by_contra hge
      have := hCz_col (x, ⟨0, mem_closedBall_self zero_le_one⟩) (y, ⟨0, mem_closedBall_self zero_le_one⟩)
        (not_lt.mp hge) hEq
      exact hxy (Prod.mk.inj this).1
    · by_contra hge
      have := hCz_col (y, ⟨0, mem_closedBall_self zero_le_one⟩) (x, ⟨0, mem_closedBall_self zero_le_one⟩)
        (not_lt.mp hge) hEq.symm
      exact hxy (Prod.mk.inj this).1.symm
  have hC_ord_fin : (orderedDPSet4D (discCoreMap4D D_contr.disc)).Finite := by
    refine (hC_fin.image (fun p : ClosedD2 × ClosedD2 => ((p.1 : Euc2), (p.2 : Euc2)))).subset ?_
    rintro ⟨u, v⟩ ⟨hu, hv, huv, hEq⟩
    refine ⟨(⟨u, hu⟩, ⟨v, hv⟩), ⟨fun h => huv (congrArg Subtype.val h), ?_⟩, rfl⟩
    change D_contr.disc.framing (⟨u, hu⟩, ⟨0, mem_closedBall_self zero_le_one⟩) =
      D_contr.disc.framing (⟨v, hv⟩, ⟨0, mem_closedBall_self zero_le_one⟩)
    rw [← D_contr.disc.extMap_eq (⟨u, hu⟩, ⟨0, mem_closedBall_self zero_le_one⟩),
      ← D_contr.disc.extMap_eq (⟨v, hv⟩, ⟨0, mem_closedBall_self zero_le_one⟩)]
    exact hEq
  have hCz_bal : discSelfInterSignSum orient D_cz.disc = 0 := by
    rw [D_contr.radZoom_signSum orient ha_z hC_ord_fin, hC_bal]
  -- Step 2: Shrink `V_seam` to `V_s ⊆ V_seam` disjoint from BOTH `D_cz`'s inner half `{‖u‖ ≤ 1/2}`
  -- AND `D_merid`'s inner disk `{‖u‖ ≤ 4/5}`!
  let K_cz_in : Set M := D_cz.disc.framing '' {p : StandardHandle | ‖(p.1 : Euc2)‖ ≤ 1 / 2}
  have hKcz_cpt : IsCompact K_cz_in :=
    (isClosed_le (continuous_norm.comp (continuous_subtype_val.comp continuous_fst)) continuous_const).isCompact.image
      D_cz.disc.framing.continuous
  let K_M_in : Set M := D_merid.disc.framing '' {p : StandardHandle | ‖(p.1 : Euc2)‖ ≤ 4 / 5}
  have hKM_cpt : IsCompact K_M_in :=
    (isClosed_le (continuous_norm.comp (continuous_subtype_val.comp continuous_fst)) continuous_const).isCompact.image
      D_merid.disc.framing.continuous
  let V_s : Set M := (V_seam ∩ K_cz_inᶜ) ∩ K_M_inᶜ
  have hVs_open : IsOpen V_s := (hVseam_open.inter hKcz_cpt.isClosed.isOpen_compl).inter hKM_cpt.isClosed.isOpen_compl
  have hVs_bdy : Set.range b_merid.map ⊆ V_s := fun y hy => by
    refine ⟨⟨hVseam_bdy hy, ?_⟩, ?_⟩
    · rintro ⟨p, hp, rfl⟩
      have hp' : ‖(p.1 : Euc2)‖ ≤ 1 / 2 := hp
      exact Set.disjoint_left.mp D_cz.open_disj_bdy ⟨p, mem_ball_zero_iff.mpr (by linarith), rfl⟩ hy
    · rintro ⟨p, hp, rfl⟩
      have hp' : ‖(p.1 : Euc2)‖ ≤ 4 / 5 := hp
      exact Set.disjoint_left.mp D_merid.open_disj_bdy ⟨p, mem_ball_zero_iff.mpr (by linarith), rfl⟩ hy
  -- Step 3: Define `F_in` (`D_cz`) and `F_out` (`D_merid ∘ circleInv2D`) on `z`-coordinates (seam at `‖z‖ = 1`)!
  let T_sig : Euc4 ≃L[ℝ] Euc4 :=
    euc4ProdCLE.trans (((ContinuousLinearEquiv.refl ℝ Euc2).prodCongr (normalTubeSignCLE ε_g hε_g)).trans euc4ProdCLE.symm)
  let F_in : Euc4 → M := D_cz.disc.extMap ∘ T_sig
  let inv4 : Euc4 → Euc4 := fun z => euc2ProdToEuc4 (circleInv2D (euc4ToEuc2Prod z).1, normalTubeSignCLE ε_g hε_g (euc4ToEuc2Prod z).2)
  let F_out : Euc4 → M := D_merid.disc.extMap ∘ inv4
  obtain ⟨U_cz_bij, hUcz_open, hUcz_sub, hUcz_bij⟩ := D_cz.exists_open_bij_nhds
  obtain ⟨U_M_bij, hUM_open, hUM_sub, hUM_bij⟩ := D_merid.exists_open_bij_nhds
  let Uin : Set Euc4 := T_sig ⁻¹' U_cz_bij
  have hUin_open : IsOpen Uin := hUcz_open.preimage T_sig.continuous
  let Uout : Set Euc4 := {z : Euc4 | (euc4ToEuc2Prod z).1 ≠ 0} ∩ inv4 ⁻¹' U_M_bij
  have hinv4_cd : ContDiffOn ℝ ∞ inv4 {z : Euc4 | (euc4ToEuc2Prod z).1 ≠ 0} :=
    euc2ProdToEuc4CLM.contDiff.comp_contDiffOn
      ((contDiffOn_circleInv2D.comp euc4FstCLM.contDiff.contDiffOn (fun _ hz => hz)).prodMk
        ((normalTubeSignCLE ε_g hε_g).contDiff.comp euc4SndCLM.contDiff).contDiffOn)
  have hUout_open : IsOpen Uout :=
    hinv4_cd.continuousOn.isOpen_inter_preimage (isOpen_ne.preimage euc4FstCLM.continuous) hUM_open
  have hFin_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F_in Uin :=
    (D_cz.disc.contMDiff_extMap.comp T_sig.contDiff.contMDiff).contMDiffOn
  have hFin_bij : ∀ z ∈ Uin, Function.Bijective (fderiv ℝ (chartAt Euc4 (F_in z) ∘ F_in) z) := fun z hz => by
    let e := chartAt Euc4 (F_in z)
    have hD_cd : ContDiffAt ℝ ∞ (e ∘ D_cz.disc.extMap) (T_sig z) :=
      contMDiffAt_iff_contDiffAt.mp
        (((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
          (e.open_source.mem_nhds (mem_chart_source Euc4 _))).comp (T_sig z) D_cz.disc.contMDiff_extMap.contMDiffAt)
    have hD_diff : DifferentiableAt ℝ (e ∘ D_cz.disc.extMap) (T_sig z) := hD_cd.differentiableAt (by simp)
    have hc : e ∘ F_in = (e ∘ D_cz.disc.extMap) ∘ T_sig := rfl
    rw [hc, fderiv_comp z hD_diff T_sig.differentiableAt, T_sig.hasFDerivAt.fderiv]
    exact (hUcz_bij (T_sig z) hz).comp T_sig.bijective
  have hFout_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F_out Uout :=
    D_merid.disc.contMDiff_extMap.comp_contMDiffOn (hinv4_cd.mono inter_subset_left).contMDiffOn
  have hinv4_bij : ∀ z : Euc4, (euc4ToEuc2Prod z).1 ≠ 0 → Function.Bijective (fderiv ℝ inv4 z) := fun z hz => by
    have hO : IsOpen {x : Euc2 | x ≠ 0} := isOpen_ne
    have hci : DifferentiableAt ℝ circleInv2D (euc4ToEuc2Prod z).1 :=
      (contDiffOn_circleInv2D.contDiffAt (hO.mem_nhds hz)).differentiableAt (by simp)
    have hfst : HasFDerivAt (fun x : Euc4 => (euc4ToEuc2Prod x).1) euc4FstCLM z := euc4FstCLM.hasFDerivAt
    have hsnd : HasFDerivAt (fun x : Euc4 => (euc4ToEuc2Prod x).2) euc4SndCLM z := euc4SndCLM.hasFDerivAt
    have hd1 : HasFDerivAt (circleInv2D ∘ fun x : Euc4 => (euc4ToEuc2Prod x).1)
        ((fderiv ℝ circleInv2D (euc4ToEuc2Prod z).1).comp euc4FstCLM) z :=
      hci.hasFDerivAt.comp z hfst
    have hd2 : HasFDerivAt ((normalTubeSignCLE ε_g hε_g : Euc2 → Euc2) ∘ fun x : Euc4 => (euc4ToEuc2Prod x).2)
        ((normalTubeSignCLE ε_g hε_g : Euc2 →L[ℝ] Euc2).comp euc4SndCLM) z :=
      (normalTubeSignCLE ε_g hε_g).hasFDerivAt.comp z hsnd
    have hfd : HasFDerivAt inv4
        (euc2ProdToEuc4CLM.comp (((fderiv ℝ circleInv2D (euc4ToEuc2Prod z).1).comp euc4FstCLM).prod
          ((normalTubeSignCLE ε_g hε_g : Euc2 →L[ℝ] Euc2).comp euc4SndCLM))) z :=
      euc2ProdToEuc4CLM.hasFDerivAt.comp z (hd1.prodMk hd2)
    rw [hfd.fderiv]
    have hprod_eq : ((fderiv ℝ circleInv2D (euc4ToEuc2Prod z).1).comp euc4FstCLM).prod
        ((normalTubeSignCLE ε_g hε_g : Euc2 →L[ℝ] Euc2).comp euc4SndCLM) =
      ((fderiv ℝ circleInv2D (euc4ToEuc2Prod z).1).prodMap (normalTubeSignCLE ε_g hε_g : Euc2 →L[ℝ] Euc2)).comp
        (euc4ProdCLE : Euc4 →L[ℝ] (Euc2 × Euc2)) := by
      ext x <;> rfl
    rw [hprod_eq]
    exact euc4ProdCLE.symm.bijective.comp
      (((bijective_fderiv_circleInv2D hz).prodMap (normalTubeSignCLE ε_g hε_g).bijective).comp euc4ProdCLE.bijective)
  have hFout_bij : ∀ z ∈ Uout, Function.Bijective (fderiv ℝ (chartAt Euc4 (F_out z) ∘ F_out) z) := fun z hz => by
    let e := chartAt Euc4 (F_out z)
    have hD_cd : ContDiffAt ℝ ∞ (e ∘ D_merid.disc.extMap) (inv4 z) :=
      contMDiffAt_iff_contDiffAt.mp
        (((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
          (e.open_source.mem_nhds (mem_chart_source Euc4 (F_out z)))).comp (inv4 z) D_merid.disc.contMDiff_extMap.contMDiffAt)
    have hD_diff : DifferentiableAt ℝ (e ∘ D_merid.disc.extMap) (inv4 z) := hD_cd.differentiableAt (by simp)
    have hi_diff : DifferentiableAt ℝ inv4 z :=
      (hinv4_cd.contDiffAt ((isOpen_ne.preimage euc4FstCLM.continuous).mem_nhds hz.1)).differentiableAt (by simp)
    have hc : e ∘ F_out = (e ∘ D_merid.disc.extMap) ∘ inv4 := rfl
    rw [hc, fderiv_comp z hD_diff hi_diff]
    exact (hUM_bij (inv4 z) hz.2).comp (hinv4_bij z hz.1)
  -- Step 4: Verify hypotheses of `glueSmooth4DAlongSeamWithInner_injOn` at `‖z.1‖ = 1` with `ε₀ = 1/2`, `ρ = 1`!
  let K_in : Set Euc4 := {z : Euc4 | 1 / 2 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 1 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1}
  have hKin_cpt : IsCompact K_in := by
    have hcl : IsClosed K_in :=
      (isClosed_le continuous_const (continuous_norm.comp euc4FstCLM.continuous)).inter
        ((isClosed_le (continuous_norm.comp euc4FstCLM.continuous) continuous_const).inter
          (isClosed_le (continuous_norm.comp euc4SndCLM.continuous) continuous_const))
    refine Metric.isCompact_of_isClosed_isBounded hcl
      ((Metric.isBounded_closedBall (x := (0 : Euc4)) (r := 2)).subset fun z hz => ?_)
    rw [mem_closedBall_zero_iff]
    have hsq : ‖z‖ ^ 2 = ‖(euc4ToEuc2Prod z).1‖ ^ 2 + ‖(euc4ToEuc2Prod z).2‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two,
        EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [euc4ToEuc2Prod]; ring
    nlinarith [norm_nonneg z, norm_nonneg (euc4ToEuc2Prod z).1, norm_nonneg (euc4ToEuc2Prod z).2, hz.2.1, hz.2.2]
  have hTsig_mem_handle : ∀ z : Euc4, ‖(euc4ToEuc2Prod z).1‖ ≤ 1 → ‖(euc4ToEuc2Prod z).2‖ ≤ 1 →
      ∃ p : StandardHandle, T_sig z = handleToEuc4 p ∧ (p.1 : Euc2) = (euc4ToEuc2Prod z).1 := fun z h1 h2 =>
    ⟨(⟨(euc4ToEuc2Prod z).1, mem_closedBall_zero_iff.mpr h1⟩,
      ⟨normalTubeSignCLE ε_g hε_g (euc4ToEuc2Prod z).2, by rw [mem_closedBall_zero_iff, normalTubeSignCLE_norm]; exact h2⟩),
     rfl, rfl⟩
  have hinv4_mem_handle : ∀ z : Euc4, 1 ≤ ‖(euc4ToEuc2Prod z).1‖ → ‖(euc4ToEuc2Prod z).2‖ ≤ 1 →
      ∃ p : StandardHandle, inv4 z = handleToEuc4 p ∧ (p.1 : Euc2) = circleInv2D (euc4ToEuc2Prod z).1 ∧
        (p.2 : Euc2) = normalTubeSignCLE ε_g hε_g (euc4ToEuc2Prod z).2 := fun z h1 h2 => by
    have hne : (euc4ToEuc2Prod z).1 ≠ 0 := norm_pos_iff.mp (by linarith)
    refine ⟨(⟨circleInv2D (euc4ToEuc2Prod z).1, by
        rw [mem_closedBall_zero_iff, circleInv2D_norm hne, inv_le_one₀ (by linarith)]; exact h1⟩,
      ⟨normalTubeSignCLE ε_g hε_g (euc4ToEuc2Prod z).2, by rw [mem_closedBall_zero_iff, normalTubeSignCLE_norm]; exact h2⟩),
      rfl, rfl, rfl⟩
  have hKin_sub : K_in ⊆ Uin := fun z hz => by
    obtain ⟨p, hp, _⟩ := hTsig_mem_handle z hz.2.1 hz.2.2
    show T_sig z ∈ U_cz_bij; rw [hp]; exact hUcz_sub ⟨p, trivial, rfl⟩
  have hOut_sub : {z : Euc4 | 1 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 1 + 1 / 2 ∧
      ‖(euc4ToEuc2Prod z).2‖ ≤ 1} ⊆ Uout := fun z hz => by
    have hne : (euc4ToEuc2Prod z).1 ≠ 0 := norm_pos_iff.mp (by linarith [hz.1])
    obtain ⟨p, hp, _, _⟩ := hinv4_mem_handle z hz.1 hz.2.2
    exact ⟨hne, by show inv4 z ∈ U_M_bij; rw [hp]; exact hUM_sub ⟨p, trivial, rfl⟩⟩
  have hFout_inj : Set.InjOn F_out {z : Euc4 | 1 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧
      ‖(euc4ToEuc2Prod z).1‖ ≤ 1 + 1 / 2 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1} := by
    intro z₁ hz₁ z₂ hz₂ hEq
    obtain ⟨p₁, hp₁, h1, _⟩ := hinv4_mem_handle z₁ hz₁.1 hz₁.2.2
    obtain ⟨p₂, hp₂, h2, _⟩ := hinv4_mem_handle z₂ hz₂.1 hz₂.2.2
    have hne1 : (euc4ToEuc2Prod z₁).1 ≠ 0 := norm_pos_iff.mp (by linarith [hz₁.1])
    have hne2 : (euc4ToEuc2Prod z₂).1 ≠ 0 := norm_pos_iff.mp (by linarith [hz₂.1])
    have hp1_ge : 2 / 3 ≤ ‖(p₁.1 : Euc2)‖ := by
      rw [h1, circleInv2D_norm hne1, show (2 / 3 : ℝ) = (3 / 2)⁻¹ by norm_num]
      exact (inv_le_inv₀ (by norm_num) (by linarith [hz₁.1])).mpr (by linarith [hz₁.2.1])
    have hp2_ge : 2 / 3 ≤ ‖(p₂.1 : Euc2)‖ := by
      rw [h2, circleInv2D_norm hne2, show (2 / 3 : ℝ) = (3 / 2)⁻¹ by norm_num]
      exact (inv_le_inv₀ (by norm_num) (by linarith [hz₂.1])).mpr (by linarith [hz₂.2.1])
    have hfEq : D_merid.disc.framing p₁ = D_merid.disc.framing p₂ := by
      rw [← D_merid.disc.extMap_eq p₁, ← D_merid.disc.extMap_eq p₂, ← hp₁, ← hp₂]; exact hEq
    have hpEq := hM_inj_col_core p₁ p₂ (Or.inl hp1_ge) (Or.inl hp2_ge) hfEq
    have hinvEq : inv4 z₁ = inv4 z₂ := by rw [hp₁, hp₂, hpEq]
    have hu_eq : (euc4ToEuc2Prod z₁).1 = (euc4ToEuc2Prod z₂).1 := by
      have := congrArg (fun w => circleInv2D (euc4ToEuc2Prod w).1) hinvEq
      simpa [inv4, circleInv2D_invol hne1, circleInv2D_invol hne2] using this
    have hv_eq : (euc4ToEuc2Prod z₁).2 = (euc4ToEuc2Prod z₂).2 := by
      have := congrArg (fun w => (euc4ToEuc2Prod w).2) hinvEq
      simpa [inv4] using (normalTubeSignCLE ε_g hε_g).injective this
    rw [← euc2ProdToEuc4_euc4ToEuc2Prod z₁, ← euc2ProdToEuc4_euc4ToEuc2Prod z₂]
    exact congrArg euc2ProdToEuc4 (Prod.ext hu_eq hv_eq)
  have hFin_inj : Set.InjOn F_in K_in := by
    intro z₁ hz₁ z₂ hz₂ hEq
    obtain ⟨p₁, hp₁, h1⟩ := hTsig_mem_handle z₁ hz₁.2.1 hz₁.2.2
    obtain ⟨p₂, hp₂, h2⟩ := hTsig_mem_handle z₂ hz₂.2.1 hz₂.2.2
    have hfEq : D_cz.disc.framing p₁ = D_cz.disc.framing p₂ := by
      rw [← D_cz.disc.extMap_eq p₁, ← D_cz.disc.extMap_eq p₂, ← hp₁, ← hp₂]; exact hEq
    have hpEq := hCz_col p₁ p₂ (by rw [h1]; exact hz₁.1) hfEq
    exact T_sig.injective (by rw [hp₁, hp₂, hpEq])
  have hAgree : ∀ z : Euc4, ‖(euc4ToEuc2Prod z).1‖ = 1 → ‖(euc4ToEuc2Prod z).2‖ ≤ 1 → F_in z = F_out z := fun z h1 h2 => by
    obtain ⟨p, hp, h1p⟩ := hTsig_mem_handle z h1.le h2
    have hinv_eq : inv4 z = handleToEuc4 p := by
      rw [← hp]; dsimp only [inv4, T_sig]; rw [circleInv2D_eq_self_of_norm_one h1]; rfl
    let q : attachingRegion := ⟨p, mem_sphere_zero_iff_norm.mpr (by rw [h1p]; exact h1)⟩
    change D_cz.disc.extMap (T_sig z) = D_merid.disc.extMap (inv4 z)
    rw [hp, hinv_eq, D_cz.disc.extMap_eq p, D_merid.disc.extMap_eq p]
    exact (D_cz.disc.agrees_boundary q).trans (D_merid.disc.agrees_boundary q).symm
  have hDisj_gl : Disjoint (F_in '' (K_in ∩ {z : Euc4 | ‖(euc4ToEuc2Prod z).1‖ < 1}))
      (F_out '' {z : Euc4 | 1 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 1 + 1 / 2 ∧
        ‖(euc4ToEuc2Prod z).2‖ ≤ 1}) := by
    rw [Set.disjoint_left]
    rintro _ ⟨z₁, ⟨hz₁, hlt₁⟩, rfl⟩ ⟨z₂, hz₂, hEq⟩
    obtain ⟨p₁, hp₁, h1p⟩ := hTsig_mem_handle z₁ hz₁.2.1 hz₁.2.2
    obtain ⟨p₂, hp₂, h2p, _⟩ := hinv4_mem_handle z₂ hz₂.1 hz₂.2.2
    have h1_open : (p₁.1 : Euc2) ∈ OpenD2 := by rw [OpenD2, mem_ball_zero_iff, h1p]; exact hlt₁
    have hfEq : D_cz.disc.framing p₁ = D_merid.disc.framing p₂ := by
      rw [← D_cz.disc.extMap_eq p₁, ← D_merid.disc.extMap_eq p₂, ← hp₁, ← hp₂]; exact hEq.symm
    by_cases h2lt : ‖(p₂.1 : Euc2)‖ < 1
    · have hmem1 : D_cz.disc.framing p₁ ∈ D_contr.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} := by
        rw [← hCz_open]; exact ⟨p₁, h1_open, rfl⟩
      exact Set.disjoint_left.mp hC_disj_M hmem1 ⟨p₂, mem_ball_zero_iff.mpr h2lt, hfEq.symm⟩
    · have h2eq : ‖(p₂.1 : Euc2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp p₂.1.2) (not_lt.mp h2lt)
      let q₂ : attachingRegion := ⟨p₂, mem_sphere_zero_iff_norm.mpr h2eq⟩
      rw [D_merid.disc.agrees_boundary q₂] at hfEq
      exact Set.disjoint_left.mp D_cz.open_disj_bdy ⟨p₁, h1_open, rfl⟩ ⟨q₂, hfEq.symm⟩
  have hSeam_V : F_out '' {z : Euc4 | ‖(euc4ToEuc2Prod z).1‖ = 1 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1} ⊆ V_s := by
    rintro _ ⟨z, ⟨h1, h2⟩, rfl⟩
    obtain ⟨p, hp, h1p, _⟩ := hinv4_mem_handle z h1.ge h2
    have hnorm1 : ‖(p.1 : Euc2)‖ = 1 := by
      rw [h1p, circleInv2D_eq_self_of_norm_one h1, h1]
    let q : attachingRegion := ⟨p, mem_sphere_zero_iff_norm.mpr hnorm1⟩
    apply hVs_bdy
    refine ⟨q, ?_⟩
    change b_merid.map q = D_merid.disc.extMap (inv4 z)
    rw [hp, D_merid.disc.extMap_eq p, D_merid.disc.agrees_boundary q]
  obtain ⟨δ_s, W_g, F_glue, hδs0, hδs8, hWg_open, hWg_in, hWg_cov, hFg_cd, hFg_bij,
      hFg_in, hFg_out, hFg_Vs, hFg_out_img, hFg_inj⟩ :=
    glueSmooth4DAlongSeamWithInner_injOn (r_in := 1 / 2) (ε₀ := 1 / 2) (ρ := 1)
      le_rfl (by norm_num) le_rfl zero_lt_one le_rfl
      hUout_open hUin_open hVs_open hKin_cpt hKin_sub
      (fun _ hz => hz.2.1) (fun _ hz => hz.2.2) (fun _ hz => hz) hOut_sub
      hFout_cd hFout_bij hFout_inj hFin_cd hFin_bij hFin_inj hAgree hDisj_gl hSeam_V
  -- Step 5: Patch `F_in` (`‖z‖ < 1 - δ_s`), `F_glue` (`1/2 < ‖z‖ < 3/2`), and `F_out` (`5/4 < ‖z‖`)
  -- into `F_z`, then rescale `F_cap y := F_z (ρ₀⁻¹ • y.1, y.2)`!
  let F_z : Euc4 → M := fun z =>
    if ‖(euc4ToEuc2Prod z).1‖ ≤ 1 - δ_s then F_in z
    else if ‖(euc4ToEuc2Prod z).1‖ < 5 / 4 then F_glue z
    else F_out z
  let F_cap : Euc4 → M := fun y => F_z (euc2ProdToEuc4 (ρ₀⁻¹ • (euc4ToEuc2Prod y).1, (euc4ToEuc2Prod y).2))
  let U_cap : Set Euc4 := {y : Euc4 | ‖(euc4ToEuc2Prod y).1‖ < 9 / 8 ∧ ‖(euc4ToEuc2Prod y).2‖ < 1}
  let L_sc : Euc2 ≃L[ℝ] Euc2 :=
    { toFun := fun u => ρ₀⁻¹ • u
      invFun := fun u => ρ₀ • u
      left_inv := fun u => by dsimp only; rw [smul_smul, mul_inv_cancel₀ hρ₀_pos.ne', one_smul]
      right_inv := fun u => by dsimp only; rw [smul_smul, inv_mul_cancel₀ hρ₀_pos.ne', one_smul]
      map_add' := fun x y => smul_add _ x y
      map_smul' := fun c x => smul_comm _ c x
      continuous_toFun := continuous_const_smul _
      continuous_invFun := continuous_const_smul _ }
  let L_res4 : Euc4 ≃L[ℝ] Euc4 :=
    euc4ProdCLE.trans ((L_sc.prodCongr (ContinuousLinearEquiv.refl ℝ Euc2)).trans euc4ProdCLE.symm)
  have hFcap_eq : F_cap = F_z ∘ L_res4 := rfl
  have hLres4_eq : ∀ y : Euc4, L_res4 y = euc2ProdToEuc4 (ρ₀⁻¹ • (euc4ToEuc2Prod y).1, (euc4ToEuc2Prod y).2) :=
    fun _ => rfl
  have hnorm_res : ∀ y : Euc4, ‖(euc4ToEuc2Prod (L_res4 y)).1‖ = ‖(euc4ToEuc2Prod y).1‖ / ρ₀ := fun y => by
    rw [hLres4_eq, euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hρ₀_pos, inv_mul_eq_div]
  have hsnd_res : ∀ y : Euc4, (euc4ToEuc2Prod (L_res4 y)).2 = (euc4ToEuc2Prod y).2 := fun y => by
    rw [hLres4_eq, euc4ToEuc2Prod_euc2ProdToEuc4]
  -- Local `EventuallyEq` of `F_z` on the 3 overlapping zones `{‖z.1‖ < 1 - δ_s}`, `{1/2 < ‖z.1‖ < 3/2}`, `{5/4 < ‖z.1‖}`!
  have hFz_ev_in : ∀ z : Euc4, ‖(euc4ToEuc2Prod z).1‖ < 1 - δ_s → F_z =ᶠ[𝓝 z] F_in := fun z hz => by
    filter_upwards [(isOpen_lt (continuous_norm.comp euc4FstCLM.continuous) continuous_const).mem_nhds hz] with q hq
    have hq' : ‖(euc4ToEuc2Prod q).1‖ < 1 - δ_s := hq
    dsimp only [F_z]; rw [ite_eq_left (le_of_lt hq')]
  have hFz_ev_gl : ∀ z : Euc4, 1 / 2 < ‖(euc4ToEuc2Prod z).1‖ → ‖(euc4ToEuc2Prod z).1‖ < 3 / 2 →
      z ∈ W_g → F_z =ᶠ[𝓝 z] F_glue := fun z h1 h2 hW => by
    have hO : IsOpen (W_g ∩ {q : Euc4 | 1 / 2 < ‖(euc4ToEuc2Prod q).1‖ ∧ ‖(euc4ToEuc2Prod q).1‖ < 3 / 2}) :=
      hWg_open.inter ((isOpen_lt continuous_const (continuous_norm.comp euc4FstCLM.continuous)).inter
        (isOpen_lt (continuous_norm.comp euc4FstCLM.continuous) continuous_const))
    filter_upwards [hO.mem_nhds ⟨hW, h1, h2⟩] with q hq
    dsimp only [F_z]
    by_cases hle : ‖(euc4ToEuc2Prod q).1‖ ≤ 1 - δ_s
    · rw [ite_eq_left hle, hFg_in q hq.1 hle]
    · push Not at hle
      rw [ite_eq_right (not_le.mpr hle)]
      by_cases hlt : ‖(euc4ToEuc2Prod q).1‖ < 5 / 4
      · rw [ite_eq_left hlt]
      · push Not at hlt
        rw [ite_eq_right (not_lt.mpr hlt), hFg_out q hq.1 (by linarith)]
  have hFz_ev_out : ∀ z : Euc4, 5 / 4 < ‖(euc4ToEuc2Prod z).1‖ → F_z =ᶠ[𝓝 z] F_out := fun z hz => by
    filter_upwards [(isOpen_lt continuous_const (continuous_norm.comp euc4FstCLM.continuous)).mem_nhds hz] with q hq
    have hq' : 5 / 4 < ‖(euc4ToEuc2Prod q).1‖ := hq
    dsimp only [F_z]
    rw [ite_eq_right (by linarith : ¬ ‖(euc4ToEuc2Prod q).1‖ ≤ 1 - δ_s),
      ite_eq_right (by linarith : ¬ ‖(euc4ToEuc2Prod q).1‖ < 5 / 4)]
  -- Check `L_res4 y` lies in the appropriate open domain for every `y ∈ U_cap`:
  have hFz_sm_bij : ∀ y ∈ U_cap,
      ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F_z (L_res4 y) ∧
      Function.Bijective (fderiv ℝ (chartAt Euc4 (F_z (L_res4 y)) ∘ F_z) (L_res4 y)) := by
    intro y hy
    set z := L_res4 y
    have hv : ‖(euc4ToEuc2Prod z).2‖ < 1 := by rw [hsnd_res]; exact hy.2
    by_cases h1 : ‖(euc4ToEuc2Prod z).1‖ < 1 - δ_s
    · have hz_in : z ∈ Uin := by
        obtain ⟨p, hp, _⟩ := hTsig_mem_handle z (by linarith) hv.le
        show T_sig z ∈ U_cz_bij; rw [hp]; exact hUcz_sub ⟨p, trivial, rfl⟩
      have hev := hFz_ev_in z h1
      refine ⟨(hFin_cd.contMDiffAt (hUin_open.mem_nhds hz_in)).congr_of_eventuallyEq hev, ?_⟩
      have hfz : F_z z = F_in z := hev.self_of_nhds
      rw [hfz, (hev.fun_comp (chartAt Euc4 (F_in z))).fderiv_eq]
      exact hFin_bij z hz_in
    · push Not at h1
      by_cases h2 : ‖(euc4ToEuc2Prod z).1‖ < 3 / 2
      · have hz_W : z ∈ W_g := by
          by_cases hle1 : ‖(euc4ToEuc2Prod z).1‖ ≤ 1
          · exact hWg_cov (Or.inl ⟨by linarith, hle1, hv.le⟩)
          · push Not at hle1
            exact hWg_cov (Or.inr ⟨hle1.le, by linarith, hv.le⟩)
        have hev := hFz_ev_gl z (by linarith) h2 hz_W
        refine ⟨(hFg_cd.contMDiffAt (hWg_open.mem_nhds hz_W)).congr_of_eventuallyEq hev, ?_⟩
        have hfz : F_z z = F_glue z := hev.self_of_nhds
        rw [hfz, (hev.fun_comp (chartAt Euc4 (F_glue z))).fderiv_eq]
        exact hFg_bij z hz_W
      · push Not at h2
        have hz_out : z ∈ Uout := by
          have hne : (euc4ToEuc2Prod z).1 ≠ 0 := norm_pos_iff.mp (by linarith)
          obtain ⟨p, hp, _, _⟩ := hinv4_mem_handle z (by linarith) hv.le
          exact ⟨hne, by show inv4 z ∈ U_M_bij; rw [hp]; exact hUM_sub ⟨p, trivial, rfl⟩⟩
        have hev := hFz_ev_out z (by linarith)
        refine ⟨(hFout_cd.contMDiffAt (hUout_open.mem_nhds hz_out)).congr_of_eventuallyEq hev, ?_⟩
        have hfz : F_z z = F_out z := hev.self_of_nhds
        rw [hfz, (hev.fun_comp (chartAt Euc4 (F_out z))).fderiv_eq]
        exact hFout_bij z hz_out
  -- Auxiliary helper for `F_z` on `{1/2 ≤ ‖z.1‖ ≤ 1/ρ₀, ‖z.2‖ ≤ 3/4}`:
  have hFz_ge1_mem : ∀ z : Euc4, 1 ≤ ‖(euc4ToEuc2Prod z).1‖ → ‖(euc4ToEuc2Prod z).1‖ ≤ ρ₀⁻¹ →
      ‖(euc4ToEuc2Prod z).2‖ ≤ 1 →
      F_z z ∈ D_merid.disc.framing '' {p : StandardHandle | ρ₀ ≤ ‖(p.1 : Euc2)‖} := by
    intro z h1 hhi hv
    have hFout_mem : ∀ w : Euc4, 1 ≤ ‖(euc4ToEuc2Prod w).1‖ → ‖(euc4ToEuc2Prod w).1‖ ≤ ρ₀⁻¹ →
        ‖(euc4ToEuc2Prod w).2‖ ≤ 1 →
        F_out w ∈ D_merid.disc.framing '' {p : StandardHandle | ρ₀ ≤ ‖(p.1 : Euc2)‖} := fun w hw1 hwhi hwv => by
      obtain ⟨p, hp, hp1, _⟩ := hinv4_mem_handle w hw1 hwv
      refine ⟨p, ?_, by change D_merid.disc.framing p = D_merid.disc.extMap (inv4 w); rw [hp, D_merid.disc.extMap_eq]⟩
      have hne : (euc4ToEuc2Prod w).1 ≠ 0 := norm_pos_iff.mp (by linarith)
      change ρ₀ ≤ ‖(p.1 : Euc2)‖
      rw [hp1, circleInv2D_norm hne]
      have := (inv_le_inv₀ (inv_pos.mpr hρ₀_pos) (by linarith : 0 < ‖(euc4ToEuc2Prod w).1‖)).mpr hwhi
      simpa using this
    dsimp only [F_z]
    rw [ite_eq_right (by linarith : ¬ ‖(euc4ToEuc2Prod z).1‖ ≤ 1 - δ_s)]
    by_cases hlt : ‖(euc4ToEuc2Prod z).1‖ < 5 / 4
    · rw [ite_eq_left hlt]
      rcases hFg_out_img z h1 (by linarith) hv with ⟨w, ⟨hw1, hw2, hw3⟩, hEq⟩
      rw [← hEq]
      have h32 : (3 / 2 : ℝ) ≤ ρ₀⁻¹ := by
        rw [le_inv_comm₀ (by norm_num) hρ₀_pos]; linarith
      exact hFout_mem w hw1 (by linarith) hw3
    · rw [ite_eq_right hlt]; exact hFout_mem z h1 hhi hv
  -- Check `F_z` avoids `K` on `{‖z.1‖ ≤ ρ₀⁻¹, ‖z.2‖ < 1}`:
  have hFz_notK : ∀ z : Euc4, ‖(euc4ToEuc2Prod z).1‖ ≤ ρ₀⁻¹ → ‖(euc4ToEuc2Prod z).2‖ < 1 → F_z z ∉ K := by
    intro z hz1 hv
    by_cases hle : ‖(euc4ToEuc2Prod z).1‖ ≤ 1 - δ_s
    · have : F_z z = F_in z := by dsimp only [F_z]; rw [ite_eq_left hle]
      rw [this]
      obtain ⟨p, hp, _⟩ := hTsig_mem_handle z (by linarith) hv.le
      change D_cz.disc.extMap (T_sig z) ∉ K; rw [hp, D_cz.disc.extMap_eq]
      exact Set.disjoint_left.mp D_cz.disc.disjoint_K ⟨p, rfl⟩
    · push Not at hle
      by_cases hle1 : ‖(euc4ToEuc2Prod z).1‖ ≤ 1
      · have : F_z z = F_glue z := by dsimp only [F_z]; rw [ite_eq_right (not_le.mpr hle), ite_eq_left (by linarith)]
        rw [this]
        exact Set.disjoint_left.mp hVseam_K (hFg_Vs z hle.le hle1 hv.le).1.1
      · push Not at hle1
        rcases hFz_ge1_mem z hle1.le hz1 hv.le with ⟨p, _, hp⟩
        rw [← hp]; exact Set.disjoint_left.mp D_merid.disc.disjoint_K ⟨p, rfl⟩
  -- Core injectivity of `F_z` on `{1/2 ≤ ‖z.1‖ ≤ ρ₀⁻¹, z.2 = 0}`:
  have hFz_inj_ann : Set.InjOn F_z {z : Euc4 | 1 / 2 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧
      ‖(euc4ToEuc2Prod z).1‖ ≤ ρ₀⁻¹ ∧ (euc4ToEuc2Prod z).2 = 0} := by
    have hEq_glue : ∀ z : Euc4, 1 / 2 ≤ ‖(euc4ToEuc2Prod z).1‖ → ‖(euc4ToEuc2Prod z).1‖ ≤ 3 / 2 →
        ‖(euc4ToEuc2Prod z).2‖ ≤ 1 → F_z z = F_glue z := fun z h1 h2 hv => by
      have hzW : z ∈ W_g := by
        by_cases hle1 : ‖(euc4ToEuc2Prod z).1‖ ≤ 1
        · exact hWg_cov (Or.inl ⟨h1, hle1, hv⟩)
        · exact hWg_cov (Or.inr ⟨(not_le.mp hle1).le, by linarith, hv⟩)
      dsimp only [F_z]
      by_cases hle : ‖(euc4ToEuc2Prod z).1‖ ≤ 1 - δ_s
      · rw [ite_eq_left hle, hFg_in z hzW hle]
      · rw [ite_eq_right hle]
        by_cases hlt : ‖(euc4ToEuc2Prod z).1‖ < 5 / 4
        · rw [ite_eq_left hlt]
        · rw [ite_eq_right hlt, hFg_out z hzW (by linarith [not_lt.mp hlt])]
    have hFout_inj_all : Set.InjOn F_out {z : Euc4 | 1 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1 ∧
        (‖(euc4ToEuc2Prod z).1‖ ≤ 3 / 2 ∨ (euc4ToEuc2Prod z).2 = 0)} := by
      intro z₁ hz₁ z₂ hz₂ hEq
      obtain ⟨p₁, hp₁, h1p, h1v⟩ := hinv4_mem_handle z₁ hz₁.1 hz₁.2.1
      obtain ⟨p₂, hp₂, h2p, h2v⟩ := hinv4_mem_handle z₂ hz₂.1 hz₂.2.1
      have hne1 : (euc4ToEuc2Prod z₁).1 ≠ 0 := norm_pos_iff.mp (by linarith [hz₁.1])
      have hne2 : (euc4ToEuc2Prod z₂).1 ≠ 0 := norm_pos_iff.mp (by linarith [hz₂.1])
      have hcond1 : 2 / 3 ≤ ‖(p₁.1 : Euc2)‖ ∨ (p₁.2 : Euc2) = 0 := by
        rcases hz₁.2.2 with hle | hv0
        · left; rw [h1p, circleInv2D_norm hne1, show (2 / 3 : ℝ) = (3 / 2)⁻¹ by norm_num]
          exact (inv_le_inv₀ (by norm_num) (by linarith [hz₁.1])).mpr hle
        · right; rw [h1v, hv0, normalTubeSignCLE_zero]
      have hcond2 : 2 / 3 ≤ ‖(p₂.1 : Euc2)‖ ∨ (p₂.2 : Euc2) = 0 := by
        rcases hz₂.2.2 with hle | hv0
        · left; rw [h2p, circleInv2D_norm hne2, show (2 / 3 : ℝ) = (3 / 2)⁻¹ by norm_num]
          exact (inv_le_inv₀ (by norm_num) (by linarith [hz₂.1])).mpr hle
        · right; rw [h2v, hv0, normalTubeSignCLE_zero]
      have hpEq := hM_inj_col_core p₁ p₂ hcond1 hcond2 (show D_merid.disc.framing p₁ = D_merid.disc.framing p₂ by
        rw [← D_merid.disc.extMap_eq p₁, ← D_merid.disc.extMap_eq p₂, ← hp₁, ← hp₂]; exact hEq)
      have hinvEq : inv4 z₁ = inv4 z₂ := by rw [hp₁, hp₂, hpEq]
      have hu_eq : (euc4ToEuc2Prod z₁).1 = (euc4ToEuc2Prod z₂).1 := by
        have := congrArg (fun w => circleInv2D (euc4ToEuc2Prod w).1) hinvEq
        simpa [inv4, circleInv2D_invol hne1, circleInv2D_invol hne2] using this
      have hv_eq : (euc4ToEuc2Prod z₁).2 = (euc4ToEuc2Prod z₂).2 := by
        have := congrArg (fun w => (euc4ToEuc2Prod w).2) hinvEq
        simpa [inv4] using (normalTubeSignCLE ε_g hε_g).injective this
      rw [← euc2ProdToEuc4_euc4ToEuc2Prod z₁, ← euc2ProdToEuc4_euc4ToEuc2Prod z₂]
      exact congrArg euc2ProdToEuc4 (Prod.ext hu_eq hv_eq)
    -- Disjointness between `{1/2 ≤ ‖z.1‖ ≤ 5/4, z.2 = 0}` and `{5/4 < ‖z.1‖, z.2 = 0}`!
    have hcross_ne : ∀ z₁ z₂ : Euc4, 1 / 2 ≤ ‖(euc4ToEuc2Prod z₁).1‖ → ‖(euc4ToEuc2Prod z₁).1‖ ≤ 5 / 4 →
        (euc4ToEuc2Prod z₁).2 = 0 → 5 / 4 < ‖(euc4ToEuc2Prod z₂).1‖ → (euc4ToEuc2Prod z₂).2 = 0 →
        F_z z₁ ≠ F_z z₂ := by
      intro z₁ z₂ h1lo h1hi hv10 h2lo hv20 hEq
      have hv1 : ‖(euc4ToEuc2Prod z₁).2‖ ≤ 1 := by rw [hv10, norm_zero]; norm_num
      have hv2 : ‖(euc4ToEuc2Prod z₂).2‖ ≤ 1 := by rw [hv20, norm_zero]; norm_num
      have h2eq : F_z z₂ = F_out z₂ := by
        dsimp only [F_z]; rw [ite_eq_right (by linarith), ite_eq_right (by linarith)]
      rw [h2eq] at hEq
      by_cases h1le1 : ‖(euc4ToEuc2Prod z₁).1‖ ≤ 1
      · by_cases h1in : ‖(euc4ToEuc2Prod z₁).1‖ ≤ 1 - δ_s
        · have h1eq : F_z z₁ = F_in z₁ := by dsimp only [F_z]; rw [ite_eq_left h1in]
          rw [h1eq] at hEq
          obtain ⟨p₁, hp₁, h1p⟩ := hTsig_mem_handle z₁ (by linarith) hv1
          obtain ⟨p₂, hp₂, h2p, _⟩ := hinv4_mem_handle z₂ (by linarith) hv2
          have h1open : (p₁.1 : Euc2) ∈ OpenD2 := by rw [OpenD2, mem_ball_zero_iff, h1p]; linarith
          have h2open : (p₂.1 : Euc2) ∈ OpenD2 := by
            rw [OpenD2, mem_ball_zero_iff, h2p, circleInv2D_norm (norm_pos_iff.mp (by linarith))]
            rw [inv_lt_one₀ (by linarith)]; linarith
          have hfEq : D_cz.disc.framing p₁ = D_merid.disc.framing p₂ := by
            rw [← D_cz.disc.extMap_eq p₁, ← D_merid.disc.extMap_eq p₂, ← hp₁, ← hp₂]; exact hEq
          exact Set.disjoint_left.mp hC_disj_M (hCz_open ▸ ⟨p₁, h1open, rfl⟩) ⟨p₂, h2open, hfEq.symm⟩
        · push Not at h1in
          have h1eq : F_z z₁ = F_glue z₁ := by
            dsimp only [F_z]; rw [ite_eq_right (not_le.mpr h1in), ite_eq_left (by linarith)]
          rw [h1eq] at hEq
          have hnotM : F_glue z₁ ∉ K_M_in := (hFg_Vs z₁ h1in.le h1le1 hv1).2
          rw [hEq] at hnotM
          obtain ⟨p₂, hp₂, h2p, _⟩ := hinv4_mem_handle z₂ (by linarith) hv2
          apply hnotM
          refine ⟨p₂, ?_, by change D_merid.disc.framing p₂ = D_merid.disc.extMap (inv4 z₂); rw [hp₂, D_merid.disc.extMap_eq]⟩
          change ‖(p₂.1 : Euc2)‖ ≤ 4 / 5
          rw [h2p, circleInv2D_norm (norm_pos_iff.mp (by linarith))]
          have : ‖(euc4ToEuc2Prod z₂).1‖⁻¹ < (5 / 4 : ℝ)⁻¹ :=
            inv_strictAnti₀ (by norm_num) h2lo
          linarith
      · push Not at h1le1
        rw [hEq_glue z₁ h1lo (by linarith) hv1] at hEq
        rcases hFg_out_img z₁ h1le1.le (by linarith) hv1 with ⟨w, ⟨hw1, hw2, hw3⟩, hGw⟩
        rw [← hGw] at hEq
        have hwz := hFout_inj_all ⟨hw1, hw3, Or.inl (by linarith)⟩ ⟨by linarith, hv2, Or.inr hv20⟩ hEq
        have hlt32 : ‖(euc4ToEuc2Prod z₂).1‖ ≤ 3 / 2 := by rw [← hwz]; linarith
        have hEq2 : F_z z₁ = F_z z₂ := by rw [hEq_glue z₁ h1lo (by linarith) hv1, ← hGw, hEq, h2eq]
        rw [hEq_glue z₁ h1lo (by linarith) hv1, hEq_glue z₂ (by linarith) hlt32 hv2] at hEq2
        have hz12 := hFg_inj (Or.inr ⟨h1le1.le, by linarith, hv1⟩) (Or.inr ⟨by linarith, by linarith, hv2⟩) hEq2
        rw [hz12] at h1hi; linarith
    intro z₁ hz₁ z₂ hz₂ hEq
    have hv1 : ‖(euc4ToEuc2Prod z₁).2‖ ≤ 1 := by rw [hz₁.2.2, norm_zero]; norm_num
    have hv2 : ‖(euc4ToEuc2Prod z₂).2‖ ≤ 1 := by rw [hz₂.2.2, norm_zero]; norm_num
    by_cases h1 : ‖(euc4ToEuc2Prod z₁).1‖ ≤ 5 / 4
    · by_cases h2 : ‖(euc4ToEuc2Prod z₂).1‖ ≤ 5 / 4
      · rw [hEq_glue z₁ hz₁.1 (by linarith) hv1, hEq_glue z₂ hz₂.1 (by linarith) hv2] at hEq
        refine hFg_inj ?_ ?_ hEq
        · by_cases hle : ‖(euc4ToEuc2Prod z₁).1‖ ≤ 1
          · exact Or.inl ⟨hz₁.1, hle, hv1⟩
          · exact Or.inr ⟨(not_le.mp hle).le, by linarith, hv1⟩
        · by_cases hle : ‖(euc4ToEuc2Prod z₂).1‖ ≤ 1
          · exact Or.inl ⟨hz₂.1, hle, hv2⟩
          · exact Or.inr ⟨(not_le.mp hle).le, by linarith, hv2⟩
      · exact absurd hEq (hcross_ne z₁ z₂ hz₁.1 h1 hz₁.2.2 (not_le.mp h2) hz₂.2.2)
    · by_cases h2 : ‖(euc4ToEuc2Prod z₂).1‖ ≤ 5 / 4
      · exact absurd hEq.symm (hcross_ne z₂ z₁ hz₂.1 h2 hz₂.2.2 (not_le.mp h1) hz₁.2.2)
      · have he1 : F_z z₁ = F_out z₁ := by
          dsimp only [F_z]; rw [ite_eq_right (by linarith [not_le.mp h1]), ite_eq_right (by linarith [not_le.mp h1])]
        have he2 : F_z z₂ = F_out z₂ := by
          dsimp only [F_z]; rw [ite_eq_right (by linarith [not_le.mp h2]), ite_eq_right (by linarith [not_le.mp h2])]
        rw [he1, he2] at hEq
        exact hFout_inj_all ⟨by linarith [not_le.mp h1], hv1, Or.inr hz₁.2.2⟩
          ⟨by linarith [not_le.mp h2], hv2, Or.inr hz₂.2.2⟩ hEq
  -- Disjointness between `{‖z.1‖ < 1/2}` and `{1/2 ≤ ‖z.1‖ ≤ ρ₀⁻¹}`:
  have hFz_disj_in_ann : Disjoint
      (F_z '' {z : Euc4 | ‖(euc4ToEuc2Prod z).1‖ < 1 / 2 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1})
      (F_z '' {z : Euc4 | 1 / 2 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ ρ₀⁻¹ ∧
        ‖(euc4ToEuc2Prod z).2‖ ≤ 1}) := by
    rw [Set.disjoint_left]
    rintro _ ⟨z₁, ⟨h1lt, hv1⟩, rfl⟩ ⟨z₂, ⟨h2lo, h2hi, hv2⟩, hEq⟩
    have h1eq : F_z z₁ = F_in z₁ := by dsimp only [F_z]; rw [ite_eq_left (by linarith)]
    rw [h1eq] at hEq
    obtain ⟨p₁, hp₁, h1p⟩ := hTsig_mem_handle z₁ (by linarith) hv1
    have h1memK : F_in z₁ ∈ K_cz_in :=
      ⟨p₁, by change ‖(p₁.1 : Euc2)‖ ≤ 1 / 2; rw [h1p]; exact h1lt.le,
       by change D_cz.disc.framing p₁ = D_cz.disc.extMap (T_sig z₁); rw [hp₁, D_cz.disc.extMap_eq]⟩
    by_cases h2in : ‖(euc4ToEuc2Prod z₂).1‖ ≤ 1 - δ_s
    · have h2eq : F_z z₂ = F_in z₂ := by dsimp only [F_z]; rw [ite_eq_left h2in]
      rw [h2eq] at hEq
      obtain ⟨p₂, hp₂, h2p⟩ := hTsig_mem_handle z₂ (by linarith) hv2
      have hfEq : D_cz.disc.framing p₂ = D_cz.disc.framing p₁ := by
        rw [← D_cz.disc.extMap_eq p₂, ← D_cz.disc.extMap_eq p₁, ← hp₂, ← hp₁]; exact hEq
      have hpEq := hCz_col p₂ p₁ (by rw [h2p]; exact h2lo) hfEq
      have hnormEq : ‖(p₂.1 : Euc2)‖ = ‖(p₁.1 : Euc2)‖ := congrArg (fun p : StandardHandle => ‖(p.1 : Euc2)‖) hpEq
      rw [h2p, h1p] at hnormEq; linarith
    · push Not at h2in
      by_cases h2le1 : ‖(euc4ToEuc2Prod z₂).1‖ ≤ 1
      · have h2eq : F_z z₂ = F_glue z₂ := by dsimp only [F_z]; rw [ite_eq_right (not_le.mpr h2in), ite_eq_left (by linarith)]
        rw [h2eq] at hEq
        exact (hFg_Vs z₂ h2in.le h2le1 hv2).1.2 (hEq ▸ h1memK)
      · push Not at h2le1
        rcases hFz_ge1_mem z₂ h2le1.le h2hi hv2 with ⟨p₂, _, hp₂⟩
        have h1open : (p₁.1 : Euc2) ∈ OpenD2 := by rw [OpenD2, mem_ball_zero_iff, h1p]; linarith
        have hfEq : D_cz.disc.framing p₁ = D_merid.disc.framing p₂ := by
          rw [← D_cz.disc.extMap_eq p₁, ← hp₁]; exact hEq.symm.trans hp₂.symm
        by_cases h2lt1 : ‖(p₂.1 : Euc2)‖ < 1
        · exact Set.disjoint_left.mp hC_disj_M (hCz_open ▸ ⟨p₁, h1open, rfl⟩) ⟨p₂, mem_ball_zero_iff.mpr h2lt1, hfEq.symm⟩
        · have h2eq1 : ‖(p₂.1 : Euc2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp p₂.1.2) (not_lt.mp h2lt1)
          let q₂ : attachingRegion := ⟨p₂, mem_sphere_zero_iff_norm.mpr h2eq1⟩
          rw [D_merid.disc.agrees_boundary q₂] at hfEq
          exact Set.disjoint_left.mp D_cz.open_disj_bdy ⟨p₁, h1open, rfl⟩ ⟨q₂, hfEq.symm⟩
  -- Helper identity for `circleInv2D (ρ₀⁻¹ • u) = ρ₀ • circleInv2D u`:
  have hinv_sc : ∀ u : Euc2, u ≠ 0 → circleInv2D (ρ₀⁻¹ • u) = ρ₀ • circleInv2D u := fun u hu => by
    unfold circleInv2D
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hρ₀_pos, mul_pow, inv_pow,
      mul_inv, inv_inv, smul_smul, smul_smul]
    congr 1
    field_simp [hρ₀_pos.ne', (norm_pos_iff.mpr hu).ne']
  -- Package all conclusions!
  refine ⟨δ_s, F_cap, D_cz, hδs0, hδs8, hCz_rng, hCz_core_rng, hCz_col,
    fun x y hxy hEq => ⟨(hCz_dp_lt x y hxy hEq).1, (hCz_dp_lt x y hxy hEq).2, hCz_tr x y hxy hEq⟩,
    hCz_fin, hCz_nt, hCz_bal, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro y hy
    exact ((hFz_sm_bij y hy).1.comp y L_res4.contDiff.contMDiff.contMDiffAt).contMDiffWithinAt
  · intro y hy
    let e := chartAt Euc4 (F_cap y)
    have hFz_diff : DifferentiableAt ℝ (e ∘ F_z) (L_res4 y) :=
      (contMDiffAt_iff_contDiffAt.mp
        (((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
          (e.open_source.mem_nhds (mem_chart_source Euc4 _))).comp (L_res4 y) (hFz_sm_bij y hy).1)).differentiableAt (by simp)
    have hc : e ∘ F_cap = (e ∘ F_z) ∘ L_res4 := rfl
    rw [hc, fderiv_comp y hFz_diff L_res4.differentiableAt, L_res4.hasFDerivAt.fderiv]
    exact (hFz_sm_bij y hy).2.comp L_res4.bijective
  · intro y hy hy1
    apply hFz_notK (L_res4 y)
    · rw [hnorm_res, div_le_iff₀ hρ₀_pos, inv_mul_cancel₀ hρ₀_pos.ne']; exact hy1
    · rw [hsnd_res]; exact hy.2
  · intro y hy1 _hy2
    change F_z (L_res4 y) = _
    have hle : ‖(euc4ToEuc2Prod (L_res4 y)).1‖ ≤ 1 - δ_s := by
      rw [hnorm_res, div_le_iff₀ hρ₀_pos]; exact hy1
    dsimp only [F_z]; rw [ite_eq_left hle]
    dsimp only [F_in, T_sig]; rw [hLres4_eq]
    change D_cz.disc.extMap (euc2ProdToEuc4 ((euc4ToEuc2Prod (euc2ProdToEuc4 _)).1,
      normalTubeSignCLE ε_g hε_g (euc4ToEuc2Prod (euc2ProdToEuc4 _)).2)) = _
    rw [euc4ToEuc2Prod_euc2ProdToEuc4]
  · intro y hy1 _hy2 _hy3
    change F_z (L_res4 y) = _
    have hge : 5 / 4 ≤ ‖(euc4ToEuc2Prod (L_res4 y)).1‖ := by
      rw [hnorm_res, le_div_iff₀ hρ₀_pos]; exact hy1
    have hne : (euc4ToEuc2Prod y).1 ≠ 0 := norm_pos_iff.mp (by nlinarith)
    dsimp only [F_z]
    rw [ite_eq_right (by linarith), ite_eq_right (not_lt.mpr hge)]
    dsimp only [F_out, inv4, Function.comp_apply]; rw [hLres4_eq, euc4ToEuc2Prod_euc2ProdToEuc4, hinv_sc _ hne]
  · intro y hlo hhi hv
    change F_z (L_res4 y) ∈ V_seam
    have h1 : 1 - δ_s ≤ ‖(euc4ToEuc2Prod (L_res4 y)).1‖ := by rw [hnorm_res, le_div_iff₀ hρ₀_pos]; exact hlo
    have h2 : ‖(euc4ToEuc2Prod (L_res4 y)).1‖ ≤ 1 := by rw [hnorm_res, div_le_one hρ₀_pos]; exact hhi
    have hv' : ‖(euc4ToEuc2Prod (L_res4 y)).2‖ ≤ 1 := by rw [hsnd_res]; linarith
    have hzW : L_res4 y ∈ W_g := hWg_cov (Or.inl ⟨by linarith, h2, hv'⟩)
    have hEq_gl : F_z (L_res4 y) = F_glue (L_res4 y) := by
      dsimp only [F_z]
      by_cases hle : ‖(euc4ToEuc2Prod (L_res4 y)).1‖ ≤ 1 - δ_s
      · rw [ite_eq_left hle, hFg_in _ hzW hle]
      · rw [ite_eq_right hle, ite_eq_left (by linarith)]
    rw [hEq_gl]
    exact (hFg_Vs _ h1 h2 hv').1.1
  · intro y hlo hhi hv
    change F_z (L_res4 y) ∈ _
    have h1 : 1 ≤ ‖(euc4ToEuc2Prod (L_res4 y)).1‖ := by rw [hnorm_res, one_le_div hρ₀_pos]; exact hlo
    have h2 : ‖(euc4ToEuc2Prod (L_res4 y)).1‖ ≤ 5 / 4 := by rw [hnorm_res, div_le_iff₀ hρ₀_pos]; exact hhi
    have hv' : ‖(euc4ToEuc2Prod (L_res4 y)).2‖ ≤ 1 := by rw [hsnd_res]; linarith
    dsimp only [F_z]
    rw [ite_eq_right (by linarith : ¬ ‖(euc4ToEuc2Prod (L_res4 y)).1‖ ≤ 1 - δ_s)]
    by_cases hlt : ‖(euc4ToEuc2Prod (L_res4 y)).1‖ < 5 / 4
    · rw [ite_eq_left hlt]
      rcases hFg_out_img (L_res4 y) h1 (by linarith) hv' with ⟨w, ⟨hw1, hw2, hw3⟩, hEq⟩
      rw [← hEq]
      obtain ⟨p, hp, hp1, _⟩ := hinv4_mem_handle w hw1 hw3
      refine ⟨p, ?_, by change D_merid.disc.framing p = D_merid.disc.extMap (inv4 w); rw [hp, D_merid.disc.extMap_eq]⟩
      change 2 / 3 ≤ ‖(p.1 : Euc2)‖
      rw [hp1, circleInv2D_norm (norm_pos_iff.mp (by linarith)), show (2 / 3 : ℝ) = (3 / 2)⁻¹ by norm_num]
      exact (inv_le_inv₀ (by norm_num) (by linarith)).mpr (by linarith)
    · rw [ite_eq_right hlt]
      obtain ⟨p, hp, hp1, _⟩ := hinv4_mem_handle (L_res4 y) h1 hv'
      refine ⟨p, ?_, by change D_merid.disc.framing p = D_merid.disc.extMap (inv4 (L_res4 y)); rw [hp, D_merid.disc.extMap_eq]⟩
      change 2 / 3 ≤ ‖(p.1 : Euc2)‖
      rw [hp1, circleInv2D_norm (norm_pos_iff.mp (by linarith)), show (2 / 3 : ℝ) = (3 / 2)⁻¹ by norm_num]
      exact (inv_le_inv₀ (by norm_num) (by linarith)).mpr (by linarith)
  · intro u₁ hu₁ u₂ hu₂ hEq
    set y₁ := euc2ProdToEuc4 (u₁, 0)
    set y₂ := euc2ProdToEuc4 (u₂, 0)
    have hz₁ : L_res4 y₁ ∈ {z : Euc4 | 1 / 2 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ ρ₀⁻¹ ∧ (euc4ToEuc2Prod z).2 = 0} :=
      ⟨by rw [hnorm_res]; dsimp only [y₁]; rw [euc4ToEuc2Prod_euc2ProdToEuc4, le_div_iff₀ hρ₀_pos]; exact hu₁.1,
       by rw [hnorm_res]; dsimp only [y₁]; rw [euc4ToEuc2Prod_euc2ProdToEuc4, div_le_iff₀ hρ₀_pos, inv_mul_cancel₀ hρ₀_pos.ne']; exact hu₁.2,
       by rw [hsnd_res]; dsimp only [y₁]; rw [euc4ToEuc2Prod_euc2ProdToEuc4]⟩
    have hz₂ : L_res4 y₂ ∈ {z : Euc4 | 1 / 2 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ ρ₀⁻¹ ∧ (euc4ToEuc2Prod z).2 = 0} :=
      ⟨by rw [hnorm_res]; dsimp only [y₂]; rw [euc4ToEuc2Prod_euc2ProdToEuc4, le_div_iff₀ hρ₀_pos]; exact hu₂.1,
       by rw [hnorm_res]; dsimp only [y₂]; rw [euc4ToEuc2Prod_euc2ProdToEuc4, div_le_iff₀ hρ₀_pos, inv_mul_cancel₀ hρ₀_pos.ne']; exact hu₂.2,
       by rw [hsnd_res]; dsimp only [y₂]; rw [euc4ToEuc2Prod_euc2ProdToEuc4]⟩
    have hyEq := L_res4.injective (hFz_inj_ann hz₁ hz₂ hEq)
    have := congrArg (fun w => (euc4ToEuc2Prod w).1) hyEq
    simpa [y₁, y₂, euc4ToEuc2Prod_euc2ProdToEuc4] using this
  · rw [Set.disjoint_left]
    rintro _ ⟨y₁, ⟨h1lt, hv1⟩, rfl⟩ ⟨y₂, ⟨h2lo, h2hi, hv2⟩, hEq⟩
    exact Set.disjoint_left.mp hFz_disj_in_ann
      ⟨L_res4 y₁, ⟨by rw [hnorm_res, div_lt_iff₀ hρ₀_pos]; exact h1lt, by rw [hsnd_res]; linarith⟩, rfl⟩
      ⟨L_res4 y₂, ⟨by rw [hnorm_res, le_div_iff₀ hρ₀_pos]; exact h2lo,
        by rw [hnorm_res, div_le_iff₀ hρ₀_pos, inv_mul_cancel₀ hρ₀_pos.ne']; exact h2hi,
        by rw [hsnd_res]; linarith⟩, hEq⟩
  · rintro _ ⟨y, ⟨hy1, hyv⟩, rfl⟩
    change F_z (L_res4 y) ∈ _
    by_cases hle : ‖(euc4ToEuc2Prod (L_res4 y)).1‖ ≤ 1 - δ_s
    · left; left
      rw [show F_z (L_res4 y) = F_in (L_res4 y) by dsimp only [F_z]; rw [ite_eq_left hle]]
      obtain ⟨p, hp, _⟩ := hTsig_mem_handle (L_res4 y) (by linarith) (by rw [hsnd_res]; linarith)
      rw [← hCz_rng]; exact ⟨p, by change D_cz.disc.framing p = D_cz.disc.extMap (T_sig (L_res4 y)); rw [hp, D_cz.disc.extMap_eq]⟩
    · push Not at hle
      by_cases hle1 : ‖(euc4ToEuc2Prod (L_res4 y)).1‖ ≤ 1
      · right
        rw [show F_z (L_res4 y) = F_glue (L_res4 y) by dsimp only [F_z]; rw [ite_eq_right (not_le.mpr hle), ite_eq_left (by linarith)]]
        exact (hFg_Vs _ hle.le hle1 (by rw [hsnd_res]; linarith)).1.1
      · push Not at hle1
        left; right
        rcases hFz_ge1_mem (L_res4 y) hle1.le
          (by rw [hnorm_res, div_le_iff₀ hρ₀_pos, inv_mul_cancel₀ hρ₀_pos.ne']; exact hy1)
          (by rw [hsnd_res]; linarith) with ⟨p, _, hp⟩
        exact ⟨p, hp⟩

end PuncturedMeridContrCap

/-! ## Part 3 — Bounded Smooth 3-Zone Disc-into-Cap Tubing (`bounded_smooth_tube_disc_into_cap`) -/

section BoundedSmoothTubeIntoCap

set_option maxHeartbeats 1200000 in
/-- **Bounded Smooth 4D Pipe-Tubing into a Punctured-Meridian Cap (`bounded_smooth_tube_disc_into_cap`)**:
Direct `SmoothCap4D` counterpart of `bounded_smooth_tube_disc_into_sphere`, taking `F_cap`
(from `exists_punctured_merid_contr_cap_ST`) instead of a global `CInfFramedSphere M K`! -/
lemma bounded_smooth_tube_disc_into_cap
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K}
    (D : CInfFramedDisc b)
    (hD_bij : ∀ p : StandardHandle, Function.Bijective
      (fderiv ℝ (chartAt Euc4 (D.extMap (handleToEuc4 p)) ∘ D.extMap) (handleToEuc4 p)))
    (F_cap : Euc4 → M)
    (hFcap_sm : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F_cap
      {y : Euc4 | ‖(euc4ToEuc2Prod y).1‖ < 9 / 8 ∧ ‖(euc4ToEuc2Prod y).2‖ < 1})
    (hFcap_bij : ∀ y ∈ {y : Euc4 | ‖(euc4ToEuc2Prod y).1‖ < 9 / 8 ∧ ‖(euc4ToEuc2Prod y).2‖ < 1},
      Function.Bijective (fderiv ℝ (chartAt Euc4 (F_cap y) ∘ F_cap) y))
    (hFcap_notK : ∀ y ∈ {y : Euc4 | ‖(euc4ToEuc2Prod y).1‖ < 9 / 8 ∧ ‖(euc4ToEuc2Prod y).2‖ < 1},
      ‖(euc4ToEuc2Prod y).1‖ ≤ 1 → F_cap y ∉ K)
    (x₀ : Euc 2) {ρ₀ : ℝ} (hρ₀_pos : 0 < ρ₀) (hball : Metric.closedBall x₀ ρ₀ ⊆ OpenD2)
    {δ_s r_t η : ℝ} (hη_pos : 0 < η) (hη_8 : η ≤ 1 / 8)
    (hη_s : 2 * η < δ_s) (hη_t : 2 * η < r_t)
    (hη_tube_bij : ∀ z : Euc4, 1 / 2 < ‖(euc4ToEuc2Prod z).1‖ → ‖(euc4ToEuc2Prod z).1‖ < 1 →
      ‖(euc4ToEuc2Prod z).2‖ ^ 2 ≤ 2 → Function.Bijective (fderiv ℝ (modelFramedTube4D η) z))
    (Φ_pipe : Euc4 → M)
    (hΦ_sm : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ_pipe
      {y : Euc4 | -δ_s < y 0 ∧ y 0 < 1 + δ_s ∧ |y 1| < r_t ∧ ‖(euc4ToEuc2Prod y).2‖ < 3 / 2})
    (hΦ_bij : ∀ y ∈ {y : Euc4 | -δ_s < y 0 ∧ y 0 < 1 + δ_s ∧ |y 1| < r_t ∧ ‖(euc4ToEuc2Prod y).2‖ < 3 / 2},
      Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ_pipe y) ∘ Φ_pipe) y))
    (hΦ_avoid : ∀ y ∈ {y : Euc4 | -δ_s < y 0 ∧ y 0 < 1 + δ_s ∧ |y 1| < r_t ∧ ‖(euc4ToEuc2Prod y).2‖ < 3 / 2},
      Φ_pipe y ∉ K)
    (hmatch_disc : ∀ x w : Euc 2, 15 / 16 * ρ₀ < ‖x - x₀‖ → ‖x - x₀‖ ≤ ρ₀ → ‖w‖ ^ 2 ≤ 2 →
      D.extMap (euc2ProdToEuc4 (x, w)) = Φ_pipe (euc2ProdToEuc4 (η • w, ρ₀⁻¹ • (x - x₀))))
    (hmatch_cap : ∀ x w : Euc 2, 1 / 2 * ρ₀ ≤ ‖x - x₀‖ → ‖x - x₀‖ < 9 / 16 * ρ₀ → ‖w‖ ^ 2 ≤ 2 →
      F_cap (euc2ProdToEuc4 ((ρ₀ / 2)⁻¹ • (x - x₀), (1 / 2 : ℝ) • w)) =
        Φ_pipe (euc2ProdToEuc4 (WithLp.toLp 2 ![1 - η * w 0, η * w 1],
          ((1 / (2 * ‖ρ₀⁻¹ • (x - x₀)‖ ^ 2)) : ℝ) • (ρ₀⁻¹ • (x - x₀))))) :
    ∃ D' : CInfFramedDisc b,
      (∀ p : StandardHandle, Function.Bijective
        (fderiv ℝ (chartAt Euc4 (D'.extMap (handleToEuc4 p)) ∘ D'.extMap) (handleToEuc4 p))) ∧
      (∀ p : StandardHandle, ρ₀ ≤ ‖(p.1 : Euc 2) - x₀‖ → D'.framing p = D.framing p) ∧
      (∀ x : ClosedD2, ρ₀ ≤ ‖(x : Euc 2) - x₀‖ → D'.core x = D.core x) ∧
      (∀ x : ClosedD2, 1 / 2 * ρ₀ ≤ ‖(x : Euc 2) - x₀‖ → ‖(x : Euc 2) - x₀‖ < ρ₀ →
        D'.core x = Φ_pipe (modelFramedTube4D η (euc2ProdToEuc4 (ρ₀⁻¹ • ((x : Euc 2) - x₀), 0)))) ∧
      (∀ x : ClosedD2, ‖(x : Euc 2) - x₀‖ < 1 / 2 * ρ₀ →
        D'.core x = F_cap (euc2ProdToEuc4 ((ρ₀ / 2)⁻¹ • ((x : Euc 2) - x₀), 0))) ∧
      (Set.range D'.framing ⊆ Set.range D.framing ∪
        (Φ_pipe '' {y : Euc4 | -δ_s < y 0 ∧ y 0 < 1 + δ_s ∧ |y 1| < r_t ∧ ‖(euc4ToEuc2Prod y).2‖ < 3 / 2}) ∪
        (F_cap '' {y : Euc4 | ‖(euc4ToEuc2Prod y).1‖ ≤ 1 ∧ ‖(euc4ToEuc2Prod y).2‖ ≤ 3 / 4})) ∧
      (D'.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆
        D.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ∪
        (Φ_pipe '' {y : Euc4 | -δ_s < y 0 ∧ y 0 < 1 + δ_s ∧ |y 1| < r_t ∧ ‖(euc4ToEuc2Prod y).2‖ < 3 / 2}) ∪
        (F_cap '' {y : Euc4 | ‖(euc4ToEuc2Prod y).1‖ ≤ 1 ∧ ‖(euc4ToEuc2Prod y).2‖ ≤ 3 / 4})) := by
  let U_pipe : Set Euc4 := {y : Euc4 | -δ_s < y 0 ∧ y 0 < 1 + δ_s ∧ |y 1| < r_t ∧ ‖(euc4ToEuc2Prod y).2‖ < 3 / 2}
  let U_cap : Set Euc4 := {y : Euc4 | ‖(euc4ToEuc2Prod y).1‖ < 9 / 8 ∧ ‖(euc4ToEuc2Prod y).2‖ < 1}
  have hU_pipe_open : IsOpen U_pipe :=
    (isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).continuous).inter
      ((isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).continuous continuous_const).inter
      ((isOpen_lt ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).continuous.abs) continuous_const).inter
      (isOpen_lt (continuous_snd.comp euc4ProdCLE.continuous).norm continuous_const)))
  have hU_cap_open : IsOpen U_cap :=
    (isOpen_lt (continuous_norm.comp euc4FstCLM.continuous) continuous_const).inter
      (isOpen_lt (continuous_norm.comp euc4SndCLM.continuous) continuous_const)
  have hnorm_sc : ∀ x : Euc 2, ‖ρ₀⁻¹ • (x - x₀)‖ = ‖x - x₀‖ / ρ₀ := fun x => by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hρ₀_pos, inv_mul_eq_div]
  have hnorm_sc2 : ∀ x : Euc 2, ‖(ρ₀ / 2)⁻¹ • (x - x₀)‖ = ‖x - x₀‖ / (ρ₀ / 2) := fun x => by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (half_pos hρ₀_pos), inv_mul_eq_div]
  have hw_half_lt1 : ∀ w : Euc 2, ‖(1 / 2 : ℝ) • wSq15 w‖ < 1 := fun w => by
    have h2 : ‖wSq15 w‖ ^ 2 ≤ 2 := wSq15_norm_sq_le_two w
    have hlt2 : ‖wSq15 w‖ < 3 / 2 := by nlinarith [norm_nonneg (wSq15 w)]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    linarith
  have hw_half_le34 : ∀ w : Euc 2, ‖(1 / 2 : ℝ) • wSq15 w‖ ≤ 3 / 4 := fun w => by
    have h2 : ‖wSq15 w‖ ^ 2 ≤ 2 := wSq15_norm_sq_le_two w
    have hlt2 : ‖wSq15 w‖ ≤ 3 / 2 := by nlinarith [norm_nonneg (wSq15 w)]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    linarith
  let rawD : Euc4 → M := fun z =>
    D.extMap (euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, wSq15 (euc4ToEuc2Prod z).2))
  let rawT : Euc4 → M := fun z =>
    Φ_pipe (modelFramedTube4D η (euc2ProdToEuc4 (ρ₀⁻¹ • ((euc4ToEuc2Prod z).1 - x₀), wSq15 (euc4ToEuc2Prod z).2)))
  let rawG : Euc4 → M := fun z =>
    F_cap (euc2ProdToEuc4 ((ρ₀ / 2)⁻¹ • ((euc4ToEuc2Prod z).1 - x₀), (1 / 2 : ℝ) • wSq15 (euc4ToEuc2Prod z).2))
  let rawExt : Euc4 → M := fun z =>
    if ρ₀ ≤ ‖(euc4ToEuc2Prod z).1 - x₀‖ then rawD z
    else if 1 / 2 * ρ₀ ≤ ‖(euc4ToEuc2Prod z).1 - x₀‖ then rawT z
    else rawG z
  have hT_in_pipe : ∀ z : Euc4, 1 / 2 * ρ₀ ≤ ‖(euc4ToEuc2Prod z).1 - x₀‖ → ‖(euc4ToEuc2Prod z).1 - x₀‖ ≤ ρ₀ →
      modelFramedTube4D η (euc2ProdToEuc4 (ρ₀⁻¹ • ((euc4ToEuc2Prod z).1 - x₀), wSq15 (euc4ToEuc2Prod z).2)) ∈ U_pipe := by
    intro z h1 h2
    have hsc1 : 1 / 2 ≤ ‖ρ₀⁻¹ • ((euc4ToEuc2Prod z).1 - x₀)‖ := by
      rw [hnorm_sc, le_div_iff₀ hρ₀_pos]; linarith
    have hsc2 : ‖ρ₀⁻¹ • ((euc4ToEuc2Prod z).1 - x₀)‖ ≤ 1 := by
      rw [hnorm_sc, div_le_one hρ₀_pos]; linarith
    have hbox := modelFramedTube4D_mem_pipeBox hη_pos hη_8 hη_s hη_t hsc1 hsc2 (wSq15_norm_sq_le_two (euc4ToEuc2Prod z).2)
    exact ⟨hbox.1, hbox.2.1, hbox.2.2.1, hbox.2.2.2.2⟩
  have hev_D : ∀ z : Euc4, 15 / 16 * ρ₀ < ‖(euc4ToEuc2Prod z).1 - x₀‖ → rawExt =ᶠ[𝓝 z] rawD := fun z hz => by
    have hO : IsOpen {q : Euc4 | 15 / 16 * ρ₀ < ‖(euc4ToEuc2Prod q).1 - x₀‖} :=
      isOpen_lt continuous_const (((continuous_fst.comp euc4ProdCLE.continuous).sub continuous_const).norm)
    filter_upwards [hO.mem_nhds hz] with q hq
    dsimp only [rawExt]
    by_cases h1 : ρ₀ ≤ ‖(euc4ToEuc2Prod q).1 - x₀‖
    · rw [ite_eq_left h1]
    · push Not at h1
      rw [ite_eq_right (not_le.mpr h1), ite_eq_left (by linarith)]
      dsimp only [rawT, rawD]
      have hsc1 : 15 / 16 < ‖ρ₀⁻¹ • ((euc4ToEuc2Prod q).1 - x₀)‖ := by
        rw [hnorm_sc, lt_div_iff₀ hρ₀_pos]; linarith [show 15 / 16 * ρ₀ < ‖(euc4ToEuc2Prod q).1 - x₀‖ from hq]
      have hsc2 : ‖ρ₀⁻¹ • ((euc4ToEuc2Prod q).1 - x₀)‖ ≤ 1 := by
        rw [hnorm_sc, div_le_one hρ₀_pos]; linarith
      rw [modelFramedTube4D_on_outer_collar η hsc1 hsc2]
      exact (hmatch_disc _ _ hq h1.le (wSq15_norm_sq_le_two _)).symm
  have hev_T : ∀ z : Euc4, 1 / 2 * ρ₀ < ‖(euc4ToEuc2Prod z).1 - x₀‖ → ‖(euc4ToEuc2Prod z).1 - x₀‖ < ρ₀ →
      rawExt =ᶠ[𝓝 z] rawT := fun z hz1 hz2 => by
    have hO : IsOpen {q : Euc4 | 1 / 2 * ρ₀ < ‖(euc4ToEuc2Prod q).1 - x₀‖ ∧ ‖(euc4ToEuc2Prod q).1 - x₀‖ < ρ₀} :=
      (isOpen_lt continuous_const (((continuous_fst.comp euc4ProdCLE.continuous).sub continuous_const).norm)).inter
        (isOpen_lt (((continuous_fst.comp euc4ProdCLE.continuous).sub continuous_const).norm) continuous_const)
    filter_upwards [hO.mem_nhds ⟨hz1, hz2⟩] with q hq
    dsimp only [rawExt]
    rw [ite_eq_right (not_le.mpr hq.2), ite_eq_left hq.1.le]
  have hev_G : ∀ z : Euc4, ‖(euc4ToEuc2Prod z).1 - x₀‖ < 9 / 16 * ρ₀ → rawExt =ᶠ[𝓝 z] rawG := fun z hz => by
    have hO : IsOpen {q : Euc4 | ‖(euc4ToEuc2Prod q).1 - x₀‖ < 9 / 16 * ρ₀} :=
      isOpen_lt (((continuous_fst.comp euc4ProdCLE.continuous).sub continuous_const).norm) continuous_const
    filter_upwards [hO.mem_nhds hz] with q hq
    dsimp only [rawExt]
    rw [ite_eq_right (by linarith [show ‖(euc4ToEuc2Prod q).1 - x₀‖ < 9 / 16 * ρ₀ from hq] : ¬ρ₀ ≤ ‖(euc4ToEuc2Prod q).1 - x₀‖)]
    by_cases h2 : 1 / 2 * ρ₀ ≤ ‖(euc4ToEuc2Prod q).1 - x₀‖
    · rw [ite_eq_left h2]
      dsimp only [rawT, rawG]
      have hsc1 : 1 / 2 ≤ ‖ρ₀⁻¹ • ((euc4ToEuc2Prod q).1 - x₀)‖ := by
        rw [hnorm_sc, le_div_iff₀ hρ₀_pos]; linarith
      have hsc2 : ‖ρ₀⁻¹ • ((euc4ToEuc2Prod q).1 - x₀)‖ < 9 / 16 := by
        rw [hnorm_sc, div_lt_iff₀ hρ₀_pos]; linarith [show ‖(euc4ToEuc2Prod q).1 - x₀‖ < 9 / 16 * ρ₀ from hq]
      rw [modelFramedTube4D_on_inner_collar η hsc1 hsc2]
      exact (hmatch_cap _ _ h2 hq (wSq15_norm_sq_le_two _)).symm
    · rw [ite_eq_right h2]
  -- Smoothness of `rawExt` on ALL of `Euc4`:
  have hrawD_sm : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ rawD :=
    D.contMDiff_extMap.comp
      (euc4ProdCLE.symm.contDiff.comp ((contDiff_fst.comp euc4ProdCLE.contDiff).prodMk
        (wSq15_contDiff.comp (contDiff_snd.comp euc4ProdCLE.contDiff)))).contMDiff
  have hrawExt_sm : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ rawExt := by
    intro z
    by_cases h1 : 15 / 16 * ρ₀ < ‖(euc4ToEuc2Prod z).1 - x₀‖
    · exact hrawD_sm.contMDiffAt.congr_of_eventuallyEq (hev_D z h1)
    · by_cases h2 : ‖(euc4ToEuc2Prod z).1 - x₀‖ < 9 / 16 * ρ₀
      · let resG : Euc4 → Euc4 := fun q =>
          euc2ProdToEuc4 ((ρ₀ / 2)⁻¹ • ((euc4ToEuc2Prod q).1 - x₀), (1 / 2 : ℝ) • wSq15 (euc4ToEuc2Prod q).2)
        have hresG_cd : ContDiff ℝ ∞ resG :=
          euc4ProdCLE.symm.contDiff.comp
            ((((contDiff_fst.comp euc4ProdCLE.contDiff).sub contDiff_const).const_smul (ρ₀ / 2)⁻¹).prodMk
              ((wSq15_contDiff.comp (contDiff_snd.comp euc4ProdCLE.contDiff)).const_smul (1 / 2 : ℝ)))
        have hresG_in : resG z ∈ U_cap := by
          refine ⟨?_, ?_⟩
          · dsimp only [resG]; rw [euc4ToEuc2Prod_euc2ProdToEuc4, hnorm_sc2, div_lt_iff₀ (half_pos hρ₀_pos)]; linarith
          · dsimp only [resG]; rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact hw_half_lt1 (euc4ToEuc2Prod z).2
        have hrawG_at : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ rawG z :=
          (hFcap_sm.contMDiffAt (hU_cap_open.mem_nhds hresG_in)).comp z hresG_cd.contMDiff.contMDiffAt
        exact hrawG_at.congr_of_eventuallyEq (hev_G z h2)
      · push Not at h1 h2
        have hz1 : 1 / 2 * ρ₀ < ‖(euc4ToEuc2Prod z).1 - x₀‖ := by linarith
        have hz2 : ‖(euc4ToEuc2Prod z).1 - x₀‖ < ρ₀ := by linarith
        let resT : Euc4 → Euc4 := fun q =>
          euc2ProdToEuc4 (ρ₀⁻¹ • ((euc4ToEuc2Prod q).1 - x₀), wSq15 (euc4ToEuc2Prod q).2)
        have hresT_cd : ContDiff ℝ ∞ resT :=
          euc4ProdCLE.symm.contDiff.comp
            ((((contDiff_fst.comp euc4ProdCLE.contDiff).sub contDiff_const).const_smul ρ₀⁻¹).prodMk
              (wSq15_contDiff.comp (contDiff_snd.comp euc4ProdCLE.contDiff)))
        have hsc1 : 1 / 2 < ‖(euc4ToEuc2Prod (resT z)).1‖ := by
          dsimp only [resT]; rw [euc4ToEuc2Prod_euc2ProdToEuc4, hnorm_sc, lt_div_iff₀ hρ₀_pos]; linarith
        have hsc2 : ‖(euc4ToEuc2Prod (resT z)).1‖ < 1 := by
          dsimp only [resT]; rw [euc4ToEuc2Prod_euc2ProdToEuc4, hnorm_sc, div_lt_one hρ₀_pos]; linarith
        have hOann : IsOpen {q : Euc4 | 1 / 2 < ‖(euc4ToEuc2Prod q).1‖ ∧ ‖(euc4ToEuc2Prod q).1‖ < 1} :=
          (isOpen_lt continuous_const (continuous_fst.comp euc4ProdCLE.continuous).norm).inter
            (isOpen_lt (continuous_fst.comp euc4ProdCLE.continuous).norm continuous_const)
        have hmt_at : ContDiffAt ℝ ∞ (modelFramedTube4D η ∘ resT) z :=
          ((contDiffOn_modelFramedTube4D_local η).contDiffAt (hOann.mem_nhds ⟨hsc1, hsc2⟩)).comp z hresT_cd.contDiffAt
        have hΦ_at : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ_pipe (modelFramedTube4D η (resT z)) :=
          hΦ_sm.contMDiffAt (hU_pipe_open.mem_nhds (hT_in_pipe z hz1.le hz2.le))
        exact (hΦ_at.comp z hmt_at.contMDiffAt).congr_of_eventuallyEq (hev_T z hz1 hz2)
  -- Bijective `fderiv` at every `p : StandardHandle`:
  have hrawExt_bij : ∀ p : StandardHandle, Function.Bijective
      (fderiv ℝ (chartAt Euc4 (rawExt (handleToEuc4 p)) ∘ rawExt) (handleToEuc4 p)) := by
    intro p
    set z := handleToEuc4 p
    have hw_norm1 : ‖(euc4ToEuc2Prod z).2‖ ^ 2 ≤ 1 := by
      have h : ‖(p.2 : Euc 2)‖ ≤ 1 := mem_closedBall_zero_iff.mp p.2.2
      dsimp only [z, handleToEuc4]; rw [euc4ToEuc2Prod_euc2ProdToEuc4]; nlinarith [norm_nonneg (p.2 : Euc 2)]
    have hw_ev_id : ∀ᶠ q in 𝓝 z, wSq15 (euc4ToEuc2Prod q).2 = (euc4ToEuc2Prod q).2 := by
      have hO : IsOpen {q : Euc4 | ‖(euc4ToEuc2Prod q).2‖ ^ 2 < 5 / 4} :=
        isOpen_lt ((continuous_snd.comp euc4ProdCLE.continuous).norm.pow 2) continuous_const
      filter_upwards [hO.mem_nhds (by linarith : ‖(euc4ToEuc2Prod z).2‖ ^ 2 < 5 / 4)] with q hq
      exact wSq15_eq_of_norm_sq_le _ hq.le
    by_cases h1 : 15 / 16 * ρ₀ < ‖(euc4ToEuc2Prod z).1 - x₀‖
    · have hev : rawExt =ᶠ[𝓝 z] D.extMap := by
        filter_upwards [hev_D z h1, hw_ev_id] with q hq1 hq2
        rw [hq1]; dsimp only [rawD]; rw [hq2, euc2ProdToEuc4_euc4ToEuc2Prod]
      have hfz : rawExt z = D.extMap z := hev.self_of_nhds
      rw [hfz, (hev.fun_comp (chartAt Euc4 (D.extMap z))).fderiv_eq]
      exact hD_bij p
    · by_cases h2 : ‖(euc4ToEuc2Prod z).1 - x₀‖ < 9 / 16 * ρ₀
      · let resG0 : Euc4 → Euc4 := fun q =>
          euc2ProdToEuc4 ((ρ₀ / 2)⁻¹ • ((euc4ToEuc2Prod q).1 - x₀), (1 / 2 : ℝ) • (euc4ToEuc2Prod q).2)
        have hev : rawExt =ᶠ[𝓝 z] F_cap ∘ resG0 := by
          filter_upwards [hev_G z h2, hw_ev_id] with q hq1 hq2
          rw [hq1]; dsimp only [rawG, resG0, Function.comp_apply]; rw [hq2]
        have hfz : rawExt z = F_cap (resG0 z) := hev.self_of_nhds
        rw [hfz, (hev.fun_comp (chartAt Euc4 (F_cap (resG0 z)))).fderiv_eq]
        have hresG0_in : resG0 z ∈ U_cap := by
          refine ⟨?_, ?_⟩
          · dsimp only [resG0]; rw [euc4ToEuc2Prod_euc2ProdToEuc4, hnorm_sc2, div_lt_iff₀ (half_pos hρ₀_pos)]; linarith
          · dsimp only [resG0]; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
            have : ‖(euc4ToEuc2Prod z).2‖ ≤ 1 := by nlinarith [norm_nonneg (euc4ToEuc2Prod z).2]
            linarith
        let c := chartAt Euc4 (F_cap (resG0 z))
        have hFcap_diff : DifferentiableAt ℝ (c ∘ F_cap) (resG0 z) :=
          (contMDiffAt_iff_contDiffAt.mp
            (((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
              (c.open_source.mem_nhds (mem_chart_source _ _))).comp (resG0 z)
              (hFcap_sm.contMDiffAt (hU_cap_open.mem_nhds hresG0_in)))).differentiableAt (by simp)
        let L_G0 : Euc4 ≃L[ℝ] Euc4 :=
          euc4ProdCLE.trans
            ((({ toFun := fun u => (ρ₀ / 2)⁻¹ • u
                 invFun := fun u => (ρ₀ / 2) • u
                 left_inv := fun u => by dsimp only; rw [smul_smul, mul_inv_cancel₀ (half_pos hρ₀_pos).ne', one_smul]
                 right_inv := fun u => by dsimp only; rw [smul_smul, inv_mul_cancel₀ (half_pos hρ₀_pos).ne', one_smul]
                 map_add' := fun a b => smul_add _ a b
                 map_smul' := fun r a => smul_comm _ r a
                 continuous_toFun := continuous_const_smul _
                 continuous_invFun := continuous_const_smul _ } : Euc2 ≃L[ℝ] Euc2).prodCongr
              ({ toFun := fun v => (1 / 2 : ℝ) • v
                 invFun := fun v => (2 : ℝ) • v
                 left_inv := fun v => by dsimp only; rw [smul_smul]; norm_num
                 right_inv := fun v => by dsimp only; rw [smul_smul]; norm_num
                 map_add' := fun a b => smul_add _ a b
                 map_smul' := fun r a => smul_comm _ r a
                 continuous_toFun := continuous_const_smul _
                 continuous_invFun := continuous_const_smul _ } : Euc2 ≃L[ℝ] Euc2)).trans
              euc4ProdCLE.symm)
        have hresG0_eq : resG0 = fun q => L_G0 q - euc2ProdToEuc4 ((ρ₀ / 2)⁻¹ • x₀, 0) := by
          funext q; dsimp only [resG0, L_G0]
          change euc2ProdToEuc4CLM ((ρ₀ / 2)⁻¹ • ((euc4ToEuc2Prod q).1 - x₀), (1 / 2 : ℝ) • (euc4ToEuc2Prod q).2) =
            euc2ProdToEuc4CLM ((ρ₀ / 2)⁻¹ • (euc4ToEuc2Prod q).1, (1 / 2 : ℝ) • (euc4ToEuc2Prod q).2) -
              euc2ProdToEuc4CLM ((ρ₀ / 2)⁻¹ • x₀, 0)
          rw [← map_sub euc2ProdToEuc4CLM]
          congr 1; apply Prod.ext <;> simp [smul_sub]
        have hresG0_hfd : HasFDerivAt resG0 (L_G0 : Euc4 →L[ℝ] Euc4) z := by
          rw [hresG0_eq]; exact L_G0.hasFDerivAt.sub_const _
        have hc_eq : (c ∘ (F_cap ∘ resG0)) = (c ∘ F_cap) ∘ resG0 := rfl
        rw [hc_eq, fderiv_comp z hFcap_diff hresG0_hfd.differentiableAt, hresG0_hfd.fderiv]
        exact (hFcap_bij (resG0 z) hresG0_in).comp L_G0.bijective
      · push Not at h1 h2
        have hz1 : 1 / 2 * ρ₀ < ‖(euc4ToEuc2Prod z).1 - x₀‖ := by linarith
        have hz2 : ‖(euc4ToEuc2Prod z).1 - x₀‖ < ρ₀ := by linarith
        let res0 : Euc4 → Euc4 := fun q => euc2ProdToEuc4 (ρ₀⁻¹ • ((euc4ToEuc2Prod q).1 - x₀), (euc4ToEuc2Prod q).2)
        have hev : rawExt =ᶠ[𝓝 z] fun q => Φ_pipe (modelFramedTube4D η (res0 q)) := by
          filter_upwards [hev_T z hz1 hz2, hw_ev_id] with q hq1 hq2
          rw [hq1]; dsimp only [rawT, res0]; rw [hq2]
        have hfz : rawExt z = Φ_pipe (modelFramedTube4D η (res0 z)) := hev.self_of_nhds
        rw [hfz, (hev.fun_comp (chartAt Euc4 (Φ_pipe (modelFramedTube4D η (res0 z))))).fderiv_eq]
        have hsc1 : 1 / 2 < ‖(euc4ToEuc2Prod (res0 z)).1‖ := by
          dsimp only [res0]; rw [euc4ToEuc2Prod_euc2ProdToEuc4, hnorm_sc, lt_div_iff₀ hρ₀_pos]; linarith
        have hsc2 : ‖(euc4ToEuc2Prod (res0 z)).1‖ < 1 := by
          dsimp only [res0]; rw [euc4ToEuc2Prod_euc2ProdToEuc4, hnorm_sc, div_lt_one hρ₀_pos]; linarith
        have hw0_sq : ‖(euc4ToEuc2Prod (res0 z)).2‖ ^ 2 ≤ 2 := by
          dsimp only [res0]; rw [euc4ToEuc2Prod_euc2ProdToEuc4]; linarith
        have hmt_in : modelFramedTube4D η (res0 z) ∈ U_pipe := by
          have hbox := modelFramedTube4D_mem_pipeBox hη_pos hη_8 hη_s hη_t hsc1.le hsc2.le hw0_sq
          exact ⟨hbox.1, hbox.2.1, hbox.2.2.1, hbox.2.2.2.2⟩
        let L_res0 : Euc4 ≃L[ℝ] Euc4 :=
          euc4ProdCLE.trans
            ((({ toFun := fun u => ρ₀⁻¹ • u
                 invFun := fun u => ρ₀ • u
                 left_inv := fun u => by dsimp only; rw [smul_smul, mul_inv_cancel₀ hρ₀_pos.ne', one_smul]
                 right_inv := fun u => by dsimp only; rw [smul_smul, inv_mul_cancel₀ hρ₀_pos.ne', one_smul]
                 map_add' := fun a b => smul_add _ a b
                 map_smul' := fun r a => smul_comm _ r a
                 continuous_toFun := continuous_const_smul _
                 continuous_invFun := continuous_const_smul _ } : Euc2 ≃L[ℝ] Euc2).prodCongr
              (ContinuousLinearEquiv.refl ℝ Euc2)).trans euc4ProdCLE.symm)
        have hres0_eq : res0 = fun q => L_res0 q - euc2ProdToEuc4 (ρ₀⁻¹ • x₀, 0) := by
          funext q; dsimp only [res0, L_res0]
          change euc2ProdToEuc4CLM (ρ₀⁻¹ • ((euc4ToEuc2Prod q).1 - x₀), (euc4ToEuc2Prod q).2) =
            euc2ProdToEuc4CLM (ρ₀⁻¹ • (euc4ToEuc2Prod q).1, (euc4ToEuc2Prod q).2) - euc2ProdToEuc4CLM (ρ₀⁻¹ • x₀, 0)
          rw [← map_sub euc2ProdToEuc4CLM]
          congr 1; apply Prod.ext <;> simp [smul_sub]
        have hres0_hfd : HasFDerivAt res0 (L_res0 : Euc4 →L[ℝ] Euc4) z := by
          rw [hres0_eq]; exact L_res0.hasFDerivAt.sub_const _
        have hOann : IsOpen {q : Euc4 | 1 / 2 < ‖(euc4ToEuc2Prod q).1‖ ∧ ‖(euc4ToEuc2Prod q).1‖ < 1} :=
          (isOpen_lt continuous_const (continuous_fst.comp euc4ProdCLE.continuous).norm).inter
            (isOpen_lt (continuous_fst.comp euc4ProdCLE.continuous).norm continuous_const)
        have hmt_diff : DifferentiableAt ℝ (modelFramedTube4D η) (res0 z) :=
          ((contDiffOn_modelFramedTube4D_local η).contDiffAt (hOann.mem_nhds ⟨hsc1, hsc2⟩)).differentiableAt (by simp)
        let c := chartAt Euc4 (Φ_pipe (modelFramedTube4D η (res0 z)))
        have hΦc_diff : DifferentiableAt ℝ (c ∘ Φ_pipe) (modelFramedTube4D η (res0 z)) :=
          (contMDiffAt_iff_contDiffAt.mp
            (((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
              (c.open_source.mem_nhds (mem_chart_source _ _))).comp _
              (hΦ_sm.contMDiffAt (hU_pipe_open.mem_nhds hmt_in)))).differentiableAt (by simp)
        have hchain : fderiv ℝ ((c ∘ Φ_pipe) ∘ (modelFramedTube4D η ∘ res0)) z =
            (fderiv ℝ (c ∘ Φ_pipe) (modelFramedTube4D η (res0 z))).comp
              ((fderiv ℝ (modelFramedTube4D η) (res0 z)).comp (fderiv ℝ res0 z)) := by
          rw [fderiv_comp z hΦc_diff (hmt_diff.comp z hres0_hfd.differentiableAt),
            fderiv_comp z hmt_diff hres0_hfd.differentiableAt]; rfl
        change Function.Bijective (fderiv ℝ ((c ∘ Φ_pipe) ∘ (modelFramedTube4D η ∘ res0)) z)
        rw [hchain, hres0_hfd.fderiv]
        exact (hΦ_bij _ hmt_in).comp ((hη_tube_bij (res0 z) hsc1 hsc2 hw0_sq).comp L_res0.bijective)
  -- Local injectivity, boundary agreement, `disjoint_K`, and packaging into `CInfFramedDisc b`:
  have hloc_inj : ∀ p : StandardHandle, ∃ U ∈ 𝓝 p, Set.InjOn (fun q : StandardHandle => rawExt (handleToEuc4 q)) U := by
    intro p
    obtain ⟨V, hV, hVinj⟩ := locally_inj_of_bijective_fderiv hrawExt_sm.contMDiffAt (hrawExt_bij p)
    refine ⟨handleToEuc4 ⁻¹' V, isEmbedding_handleToEuc4.continuous.continuousAt.preimage_mem_nhds hV,
      fun q₁ hq₁ q₂ hq₂ hEq => isEmbedding_handleToEuc4.injective (hVinj hq₁ hq₂ hEq)⟩
  have hD'_fr_sub : ∀ p : StandardHandle, rawExt (handleToEuc4 p) ∈
      Set.range D.framing ∪ (Φ_pipe '' U_pipe) ∪
        (F_cap '' {y : Euc4 | ‖(euc4ToEuc2Prod y).1‖ ≤ 1 ∧ ‖(euc4ToEuc2Prod y).2‖ ≤ 3 / 4}) := by
    intro p
    have hw1 : wSq15 (p.2 : Euc 2) = (p.2 : Euc 2) :=
      wSq15_eq_of_norm_sq_le _ (by have h := mem_closedBall_zero_iff.mp p.2.2; nlinarith [norm_nonneg (p.2 : Euc 2)])
    dsimp only [rawExt, handleToEuc4]
    rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    by_cases h1 : ρ₀ ≤ ‖(p.1 : Euc 2) - x₀‖
    · left; left
      rw [ite_eq_left h1]; dsimp only [rawD, handleToEuc4]
      rw [euc4ToEuc2Prod_euc2ProdToEuc4, hw1]; dsimp only
      change D.extMap (handleToEuc4 p) ∈ _; rw [D.extMap_eq p]; exact ⟨p, rfl⟩
    · push Not at h1
      rw [ite_eq_right (not_le.mpr h1)]
      by_cases h2 : 1 / 2 * ρ₀ ≤ ‖(p.1 : Euc 2) - x₀‖
      · left; right
        rw [ite_eq_left h2]
        exact ⟨_, hT_in_pipe (handleToEuc4 p)
          (by simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using h2)
          (by simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using h1.le), rfl⟩
      · push Not at h2
        right
        rw [ite_eq_right (not_le.mpr h2)]
        refine ⟨euc2ProdToEuc4 ((ρ₀ / 2)⁻¹ • ((p.1 : Euc 2) - x₀), (1 / 2 : ℝ) • wSq15 (p.2 : Euc 2)), ⟨?_, ?_⟩, ?_⟩
        · rw [euc4ToEuc2Prod_euc2ProdToEuc4, hnorm_sc2, div_le_one (half_pos hρ₀_pos)]; linarith
        · rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact hw_half_le34 (p.2 : Euc 2)
        · dsimp only [rawG, handleToEuc4]; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
  have hD'_notK : Disjoint (Set.range fun p : StandardHandle => rawExt (handleToEuc4 p)) K := by
    rw [Set.disjoint_left]
    rintro _ ⟨p, rfl⟩ hK
    dsimp only at hK
    rcases hD'_fr_sub p with (hD | ⟨y, hy, hEq⟩) | ⟨y, hy, hEq⟩
    · exact Set.disjoint_left.mp D.disjoint_K hD hK
    · rw [← hEq] at hK; exact hΦ_avoid y hy hK
    · rw [← hEq] at hK
      exact hFcap_notK y ⟨by linarith [hy.1], by linarith [hy.2]⟩ hy.1 hK
  let D' : CInfFramedDisc b :=
    { framing := ⟨fun p => rawExt (handleToEuc4 p), hrawExt_sm.continuous.comp isEmbedding_handleToEuc4.continuous⟩
      agrees_boundary := fun q => by
        have hgt : ρ₀ ≤ ‖(q.1.1 : Euc 2) - x₀‖ := by
          by_contra hlt; push Not at hlt
          have hmem : (q.1.1 : Euc 2) ∈ OpenD2 := hball (by rw [Metric.mem_closedBall, dist_eq_norm]; exact hlt.le)
          have h1 : ‖(q.1.1 : Euc 2)‖ = 1 := mem_sphere_zero_iff_norm.mp q.2
          have h2 : ‖(q.1.1 : Euc 2)‖ < 1 := mem_ball_zero_iff.mp hmem
          linarith
        have hw1 : wSq15 (q.1.2 : Euc 2) = (q.1.2 : Euc 2) :=
          wSq15_eq_of_norm_sq_le _ (by have h := mem_closedBall_zero_iff.mp q.1.2.2; nlinarith [norm_nonneg (q.1.2 : Euc 2)])
        change rawExt (handleToEuc4 q.1) = b.map q
        dsimp only [rawExt, handleToEuc4]; rw [euc4ToEuc2Prod_euc2ProdToEuc4, ite_eq_left hgt]
        dsimp only [rawD, handleToEuc4]
        rw [euc4ToEuc2Prod_euc2ProdToEuc4, hw1]; dsimp only
        change D.extMap (handleToEuc4 q.1) = b.map q
        rw [D.extMap_eq q.1, D.agrees_boundary q]
      disjoint_K := hD'_notK
      locally_injective := hloc_inj
      extMap := rawExt
      contMDiff_extMap := hrawExt_sm
      extMap_eq := fun _ => rfl }
  refine ⟨D', hrawExt_bij, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp
    have hw1 : wSq15 (p.2 : Euc 2) = (p.2 : Euc 2) :=
      wSq15_eq_of_norm_sq_le _ (by have h := mem_closedBall_zero_iff.mp p.2.2; nlinarith [norm_nonneg (p.2 : Euc 2)])
    change rawExt (handleToEuc4 p) = D.framing p
    dsimp only [rawExt, handleToEuc4]; rw [euc4ToEuc2Prod_euc2ProdToEuc4, ite_eq_left hp]
    dsimp only [rawD, handleToEuc4]; rw [euc4ToEuc2Prod_euc2ProdToEuc4, hw1]; dsimp only
    exact D.extMap_eq p
  · intro x hx
    change rawExt (handleToEuc4 (x, ⟨0, mem_closedBall_self zero_le_one⟩)) = D.core x
    dsimp only [rawExt, handleToEuc4]; rw [euc4ToEuc2Prod_euc2ProdToEuc4, ite_eq_left hx]
    dsimp only [rawD, handleToEuc4]
    rw [euc4ToEuc2Prod_euc2ProdToEuc4, wSq15_zero]; dsimp only
    change D.extMap (handleToEuc4 (x, ⟨0, mem_closedBall_self zero_le_one⟩)) = D.core x
    rw [D.extMap_eq]; rfl
  · intro x hx1 hx2
    change rawExt (handleToEuc4 (x, ⟨0, mem_closedBall_self zero_le_one⟩)) = _
    dsimp only [rawExt, handleToEuc4]
    rw [euc4ToEuc2Prod_euc2ProdToEuc4, ite_eq_right (not_le.mpr hx2), ite_eq_left hx1]
    dsimp only [rawT, handleToEuc4]
    rw [euc4ToEuc2Prod_euc2ProdToEuc4, wSq15_zero]
  · intro x hx
    change rawExt (handleToEuc4 (x, ⟨0, mem_closedBall_self zero_le_one⟩)) = _
    dsimp only [rawExt, handleToEuc4]
    rw [euc4ToEuc2Prod_euc2ProdToEuc4, ite_eq_right (not_le.mpr (by linarith)), ite_eq_right (not_le.mpr hx)]
    dsimp only [rawG, handleToEuc4]
    rw [euc4ToEuc2Prod_euc2ProdToEuc4, wSq15_zero, smul_zero]
  · rintro _ ⟨p, rfl⟩; exact hD'_fr_sub p
  · rintro _ ⟨p, hp, rfl⟩
    have hw1 : wSq15 (p.2 : Euc 2) = (p.2 : Euc 2) :=
      wSq15_eq_of_norm_sq_le _ (by have h := mem_closedBall_zero_iff.mp p.2.2; nlinarith [norm_nonneg (p.2 : Euc 2)])
    change rawExt (handleToEuc4 p) ∈ _
    dsimp only [rawExt, handleToEuc4]; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    by_cases h1 : ρ₀ ≤ ‖(p.1 : Euc 2) - x₀‖
    · left; left
      rw [ite_eq_left h1]; dsimp only [rawD, handleToEuc4]
      rw [euc4ToEuc2Prod_euc2ProdToEuc4, hw1]; dsimp only
      change D.extMap (handleToEuc4 p) ∈ _; rw [D.extMap_eq p]; exact ⟨p, hp, rfl⟩
    · push Not at h1
      rw [ite_eq_right (not_le.mpr h1)]
      by_cases h2 : 1 / 2 * ρ₀ ≤ ‖(p.1 : Euc 2) - x₀‖
      · left; right
        rw [ite_eq_left h2]
        exact ⟨_, hT_in_pipe (handleToEuc4 p)
          (by simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using h2)
          (by simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using h1.le), rfl⟩
      · push Not at h2
        right
        rw [ite_eq_right (not_le.mpr h2)]
        refine ⟨euc2ProdToEuc4 ((ρ₀ / 2)⁻¹ • ((p.1 : Euc 2) - x₀), (1 / 2 : ℝ) • wSq15 (p.2 : Euc 2)), ⟨?_, ?_⟩, ?_⟩
        · rw [euc4ToEuc2Prod_euc2ProdToEuc4, hnorm_sc2, div_le_one (half_pos hρ₀_pos)]; linarith
        · rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact hw_half_le34 (p.2 : Euc 2)
        · dsimp only [rawG, handleToEuc4]; rw [euc4ToEuc2Prod_euc2ProdToEuc4]

end BoundedSmoothTubeIntoCap

/-! ## Part 4 — Guiding-Arc Tubing into Punctured-Meridian + Contraction Cap (`disc_tube_along_guiding_arc_into_cap_4d`) -/

section GuidingArcTubeIntoCap

/-- `orient.chartSign e` is constant on any preconnected subset `S ⊆ e.source`. -/
lemma extSphere_chartSign_const_of_isPreconnected
    {M : Type*} [TopologicalSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (orient : SmoothOrientation4D M)
    {e : OpenPartialHomeomorph M Euc4} (he : e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ M)
    {S : Set M} (hS_conn : IsPreconnected S) (hS_sub : S ⊆ e.source)
    {p q : M} (hp : p ∈ S) (hq : q ∈ S) :
    orient.chartSign e p = orient.chartSign e q := by
  let U1 : Set M := {x ∈ e.source | orient.chartSign e x = orient.chartSign e p}
  let U2 : Set M := {x ∈ e.source | orient.chartSign e x ≠ orient.chartSign e p}
  have hU1_open : IsOpen U1 := by
    rw [isOpen_iff_mem_nhds]; intro x hx
    filter_upwards [e.open_source.mem_nhds hx.1, orient.chartSign_locallyConstant e he x hx.1] with y hy1 hy2
    exact ⟨hy1, hy2.trans hx.2⟩
  have hU2_open : IsOpen U2 := by
    rw [isOpen_iff_mem_nhds]; intro x hx
    filter_upwards [e.open_source.mem_nhds hx.1, orient.chartSign_locallyConstant e he x hx.1] with y hy1 hy2
    exact ⟨hy1, fun h => hx.2 (hy2.symm.trans h)⟩
  have hsub : S ⊆ U1 ∪ U2 := fun x hx => by
    by_cases h : orient.chartSign e x = orient.chartSign e p
    · exact Or.inl ⟨hS_sub hx, h⟩
    · exact Or.inr ⟨hS_sub hx, h⟩
  have hnot_u2 : ¬ (S ∩ U2).Nonempty := by
    intro hne
    have h1 : (S ∩ U1).Nonempty := ⟨p, hp, hS_sub hp, rfl⟩
    obtain ⟨x, _, hx1, hx2⟩ := hS_conn U1 U2 hU1_open hU2_open hsub h1 hne
    exact hx2.2 hx1.2
  by_contra hne
  exact hnot_u2 ⟨q, hq, hS_sub hq, Ne.symm hne⟩

/-- Determinant of a `4×4` real matrix whose first two columns are `e₀, e₁` equals the determinant
of its bottom-right `2×2` block. -/
private lemma det_fin4_block_I2 (A : Matrix (Fin 4) (Fin 4) ℝ)
    (h00 : A 0 0 = 1) (h10 : A 1 0 = 0) (h20 : A 2 0 = 0) (h30 : A 3 0 = 0)
    (_h01 : A 0 1 = 0) (h11 : A 1 1 = 1) (h21 : A 2 1 = 0) (h31 : A 3 1 = 0) :
    A.det = A 2 2 * A 3 3 - A 2 3 * A 3 2 := by
  rw [Matrix.det_succ_column_zero, Fin.sum_univ_four]
  simp only [Fin.isValue, Fin.val_zero, pow_zero, one_mul, h00, h10, h20, h30,
    mul_zero, zero_mul, add_zero]
  rw [Matrix.det_succ_column_zero, Fin.sum_univ_three]
  simp only [Matrix.submatrix_apply, Fin.succAbove_zero, Fin.succ_zero_eq_one,
    Fin.succ_one_eq_two, Fin.val_zero, pow_zero, one_mul, Fin.isValue]
  have h31' : A (Fin.succ (2 : Fin 3)) 1 = 0 := h31
  rw [h11, h21, h31']
  simp only [one_mul, zero_mul, mul_zero, add_zero]
  rw [Matrix.det_fin_two]
  rfl

/-- In a maximal-atlas chart `e` where `α` is the horizontal slice `e ∘ α =ᶠ (·, 0)` near `x`,
`manifoldTransverseSign4D orient α β x y` equals `orient.chartSign e (α x)` times the sign of
`det(fderiv ℝ (fun w => (euc4ToEuc2Prod (e (β w))).2) y)`! -/
lemma manifoldTransverseSign4D_horiz_eq_det_snd
    {M : Type*} [TopologicalSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (orient : SmoothOrientation4D M)
    {e : OpenPartialHomeomorph M Euc4} (he_max : e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ M)
    {α β : Euc 2 → M} {x y : Euc 2}
    (hα : ContMDiffAt (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ α x)
    (hβ : ContMDiffAt (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ β y)
    (hEq : α x = β y) (hsrc : α x ∈ e.source)
    (hα_horiz : ∀ᶠ a in 𝓝 x, e (α a) = euc2ProdToEuc4 (a, 0)) :
    manifoldTransverseSign4D orient α β x y =
      orient.chartSign e (α x) *
        (let d := LinearMap.det (fderiv ℝ (fun w : Euc 2 => (euc4ToEuc2Prod (e (β w))).2) y).toLinearMap
         if 0 < d then 1 else if d < 0 then -1 else 0) := by
  rw [manifoldTransverseSign4D_eq_of_chart orient hα hβ hEq he_max hsrc]
  congr 1
  unfold transverseSign
  set h22 : 2 + 2 = 4 := by norm_num
  have hβ_cd : ContDiffAt ℝ ∞ (e ∘ β) y :=
    contMDiffAt_iff_contDiffAt.mp <|
      ((contMDiffOn_of_mem_maximalAtlas he_max).contMDiffAt (e.open_source.mem_nhds (hEq ▸ hsrc))).comp y hβ
  have hβ_diff : DifferentiableAt ℝ (e ∘ β) y := hβ_cd.differentiableAt (by simp)
  have hα_fderiv : fderiv ℝ (e ∘ α) x =
      (euc4ProdCLE.symm : (Euc 2 × Euc 2) →L[ℝ] Euc4).comp (ContinuousLinearMap.inl ℝ (Euc 2) (Euc 2)) := by
    have hfd : HasFDerivAt (fun a : Euc 2 => euc2ProdToEuc4 (a, 0))
        ((euc4ProdCLE.symm : (Euc 2 × Euc 2) →L[ℝ] Euc4).comp (ContinuousLinearMap.inl ℝ (Euc 2) (Euc 2))) x :=
      (euc4ProdCLE.symm.toContinuousLinearMap.comp (ContinuousLinearMap.inl ℝ (Euc 2) (Euc 2))).hasFDerivAt
    exact (Filter.EventuallyEq.fderiv_eq hα_horiz).trans hfd.fderiv
  have hsnd_fderiv : fderiv ℝ (fun w : Euc 2 => (euc4ToEuc2Prod (e (β w))).2) y =
      ((ContinuousLinearMap.snd ℝ (Euc 2) (Euc 2)).comp (euc4ProdCLE : Euc4 →L[ℝ] (Euc 2 × Euc 2))).comp
        (fderiv ℝ (e ∘ β) y) := by
    have h := (((ContinuousLinearMap.snd ℝ (Euc 2) (Euc 2)).comp
      (euc4ProdCLE : Euc4 →L[ℝ] (Euc 2 × Euc 2))).hasFDerivAt.comp y hβ_diff.hasFDerivAt).fderiv
    exact h
  have hdet_eq : LinearMap.det (transverseDiffMap h22 (e ∘ α) (e ∘ β) x y).toLinearMap =
      LinearMap.det (fderiv ℝ (fun w : Euc 2 => (euc4ToEuc2Prod (e (β w))).2) y).toLinearMap := by
    rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis,
      ← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis]
    set A := LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis (transverseDiffMap h22 (e ∘ α) (e ∘ β) x y).toLinearMap
    set B := LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
      (fderiv ℝ (fun w : Euc 2 => (euc4ToEuc2Prod (e (β w))).2) y).toLinearMap
    have hA_col : ∀ (i j : Fin 4),
        A i j = (transverseDiffMap h22 (e ∘ α) (e ∘ β) x y ((EuclideanSpace.basisFun (Fin 4) ℝ).toBasis j)) i := fun i j => by
      dsimp only [A]; rw [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr]; rfl
    have hB_col : ∀ (i j : Fin 2),
        B i j = (fderiv ℝ (fun w : Euc 2 => (euc4ToEuc2Prod (e (β w))).2) y ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis j)) i := fun i j => by
      dsimp only [B]; rw [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr]; rfl
    have hA0 : ∀ i : Fin 4, A i 0 = if i = 0 then 1 else 0 := fun i => by
      rw [hA_col, transverseDiffMap, add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hα_fderiv]
      have hpL : projLeft h22 ((EuclideanSpace.basisFun (Fin 4) ℝ).toBasis 0) = (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis 0 := by
        ext k; fin_cases k <;> simp [projLeft, prodEucEquiv, EuclideanSpace.basisFun_apply, EuclideanSpace.single]
      have hpR : projRight h22 ((EuclideanSpace.basisFun (Fin 4) ℝ).toBasis 0) = 0 := by
        ext k; fin_cases k <;> simp [projRight, prodEucEquiv, EuclideanSpace.basisFun_apply, EuclideanSpace.single]
      rw [hpL, hpR, ContinuousLinearMap.map_zero, add_zero]
      fin_cases i
      · change ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis 0) 0 = 1
        simp [EuclideanSpace.basisFun_apply, EuclideanSpace.single]
      · change ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis 0) 1 = 0
        simp [EuclideanSpace.basisFun_apply, EuclideanSpace.single]
      · change (0 : Euc 2) 0 = 0; simp
      · change (0 : Euc 2) 1 = 0; simp
    have hA1 : ∀ i : Fin 4, A i 1 = if i = 1 then 1 else 0 := fun i => by
      rw [hA_col, transverseDiffMap, add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hα_fderiv]
      have hpL : projLeft h22 ((EuclideanSpace.basisFun (Fin 4) ℝ).toBasis 1) = (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis 1 := by
        ext k; fin_cases k <;> simp [projLeft, prodEucEquiv, EuclideanSpace.basisFun_apply, EuclideanSpace.single]
      have hpR : projRight h22 ((EuclideanSpace.basisFun (Fin 4) ℝ).toBasis 1) = 0 := by
        ext k; fin_cases k <;> simp [projRight, prodEucEquiv, EuclideanSpace.basisFun_apply, EuclideanSpace.single]
      rw [hpL, hpR, ContinuousLinearMap.map_zero, add_zero]
      fin_cases i
      · change ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis 1) 0 = 0
        simp [EuclideanSpace.basisFun_apply, EuclideanSpace.single]
      · change ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis 1) 1 = 1
        simp [EuclideanSpace.basisFun_apply, EuclideanSpace.single]
      · change (0 : Euc 2) 0 = 0; simp
      · change (0 : Euc 2) 1 = 0; simp
    have hA2 : ∀ k : Fin 2, A ⟨k.1 + 2, by omega⟩ 2 = B k 0 := fun k => by
      rw [hA_col, hB_col, transverseDiffMap, add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hsnd_fderiv]
      have hpL : projLeft h22 ((EuclideanSpace.basisFun (Fin 4) ℝ).toBasis 2) = 0 := by
        ext r; fin_cases r <;> simp [projLeft, prodEucEquiv, EuclideanSpace.basisFun_apply, EuclideanSpace.single]
      have hpR : projRight h22 ((EuclideanSpace.basisFun (Fin 4) ℝ).toBasis 2) = (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis 0 := by
        ext r; fin_cases r <;> simp [projRight, prodEucEquiv, EuclideanSpace.basisFun_apply, EuclideanSpace.single]
      rw [hpL, hpR, ContinuousLinearMap.map_zero, zero_add]
      fin_cases k <;> rfl
    have hA3 : ∀ k : Fin 2, A ⟨k.1 + 2, by omega⟩ 3 = B k 1 := fun k => by
      rw [hA_col, hB_col, transverseDiffMap, add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hsnd_fderiv]
      have hpL : projLeft h22 ((EuclideanSpace.basisFun (Fin 4) ℝ).toBasis 3) = 0 := by
        ext r; fin_cases r <;> simp [projLeft, prodEucEquiv, EuclideanSpace.basisFun_apply, EuclideanSpace.single]
      have hpR : projRight h22 ((EuclideanSpace.basisFun (Fin 4) ℝ).toBasis 3) = (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis 1 := by
        ext r; fin_cases r <;> simp [projRight, prodEucEquiv, EuclideanSpace.basisFun_apply, EuclideanSpace.single]
      rw [hpL, hpR, ContinuousLinearMap.map_zero, zero_add]
      fin_cases k <;> rfl
    rw [det_fin4_block_I2 A (by simpa using hA0 0) (by simpa using hA0 1) (by simpa using hA0 2) (by simpa using hA0 3)
      (by simpa using hA1 0) (by simpa using hA1 1) (by simpa using hA1 2) (by simpa using hA1 3),
      Matrix.det_fin_two]
    have h22' : A 2 2 = B 0 0 := hA2 0
    have h32' : A 3 2 = B 1 0 := hA2 1
    have h23' : A 2 3 = B 0 1 := hA3 0
    have h33' : A 3 3 = B 1 1 := hA3 1
    rw [h22', h32', h23', h33']
  rw [hdet_eq]

/-- Metric-separation helper: given compact `B` (`range b_merid.map`), open `V ⊇ B`, compact `C_avoid`
disjoint from `B`, and compact `K_arc ⊆ OpenD2` with `discCoreMap4D F '' K_arc` disjoint from `B`,
produces open `V_s0 ⊆ V` containing `B` and `r_sep_V > 0` such that `V_s0` is disjoint from BOTH
`C_avoid` and the normal tube `F.extMap '' (euc2ProdToEuc4 '' (K_arc ×ˢ ball 0 r_sep_V))`! -/
lemma extSphere_open_nbhd_disjoint_compact_tube
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b_F : FramedDiskBoundary M K} (F : CInfFramedDisc b_F)
    {B V C_avoid : Set M} (hB_cpt : IsCompact B) (hV_open : IsOpen V) (hBV : B ⊆ V)
    (hC_cpt : IsCompact C_avoid) (hBC : Disjoint B C_avoid)
    {K_arc : Set (Euc 2)} (hK_cpt : IsCompact K_arc)
    (hBK : Disjoint B (discCoreMap4D F '' K_arc)) :
    ∃ (V_s0 : Set M) (r_sep_V : ℝ),
      IsOpen V_s0 ∧ V_s0 ⊆ V ∧ B ⊆ V_s0 ∧ 0 < r_sep_V ∧
      Disjoint V_s0 C_avoid ∧
      Disjoint (F.extMap '' (euc2ProdToEuc4 '' (K_arc ×ˢ Metric.ball (0 : Euc 2) r_sep_V))) V_s0 := by
  classical
  by_cases hBne : B.Nonempty
  · by_cases hKne : K_arc.Nonempty
    · have hFK_cpt : IsCompact (discCoreMap4D F '' K_arc) :=
        hK_cpt.image (F.contMDiff_extMap.continuous.comp
          (euc4ProdCLE.symm.continuous.comp (continuous_id.prodMk continuous_const)))
      obtain ⟨x₀, hx₀, hmin⟩ := hFK_cpt.exists_isMinOn (hKne.image _)
        (Metric.continuous_infDist_pt B).continuousOn
      have hd0_pos : 0 < Metric.infDist x₀ B :=
        (hB_cpt.isClosed.notMem_iff_infDist_pos hBne).mp fun hxB =>
          Set.disjoint_left.mp hBK hxB hx₀
      set d0 : ℝ := Metric.infDist x₀ B
      let V_s0 : Set M := (V ∩ C_avoidᶜ) ∩ {m : M | Metric.infDist m B < d0 / 2}
      have hVs0_open : IsOpen V_s0 :=
        (hV_open.inter hC_cpt.isClosed.isOpen_compl).inter
          (isOpen_lt (Metric.continuous_infDist_pt B) continuous_const)
      have hB_sub : B ⊆ V_s0 := fun m hm =>
        ⟨⟨hBV hm, fun hmC => Set.disjoint_left.mp hBC hm hmC⟩,
         by show Metric.infDist m B < d0 / 2; rw [Metric.infDist_zero_of_mem hm]; positivity⟩
      have hOpen_ext : IsOpen {p : Euc 2 × Euc 2 | d0 / 2 < Metric.infDist (F.extMap (euc2ProdToEuc4 p)) B} :=
        isOpen_lt continuous_const ((Metric.continuous_infDist_pt B).comp
          (F.contMDiff_extMap.continuous.comp euc4ProdCLE.symm.continuous))
      have hK0_sub : ∀ x ∈ K_arc, (x, (0 : Euc 2)) ∈ {p : Euc 2 × Euc 2 | d0 / 2 < Metric.infDist (F.extMap (euc2ProdToEuc4 p)) B} := by
        intro x hx
        show d0 / 2 < Metric.infDist (discCoreMap4D F x) B
        have hle : d0 ≤ Metric.infDist (discCoreMap4D F x) B := hmin ⟨x, hx, rfl⟩
        linarith
      -- Compact tube radius `r_sep_V > 0`:
      have hrad : ∀ x ∈ K_arc, ∃ rx > 0, Metric.ball x rx ×ˢ Metric.ball (0 : Euc 2) rx ⊆
          {p : Euc 2 × Euc 2 | d0 / 2 < Metric.infDist (F.extMap (euc2ProdToEuc4 p)) B} := by
        intro x hx
        obtain ⟨rx, hrx, hsub⟩ := Metric.mem_nhds_iff.mp (hOpen_ext.mem_nhds (hK0_sub x hx))
        refine ⟨rx, hrx, fun p hp => hsub ?_⟩
        rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
        exact ⟨Metric.mem_ball.mp hp.1, Metric.mem_ball.mp hp.2⟩
      choose rx hrx hrx_sub using hrad
      let Ucov : Euc 2 → Set (Euc 2) := fun x => if hx : x ∈ K_arc then Metric.ball x (rx x hx) else ∅
      have hUcov_open : ∀ x ∈ K_arc, IsOpen (Ucov x) := fun x hx => by
        dsimp only [Ucov]; rw [dite_eq_left hx]; exact Metric.isOpen_ball
      have hUcov_cov : K_arc ⊆ ⋃ x ∈ K_arc, Ucov x := fun x hx =>
        Set.mem_biUnion hx (by dsimp only [Ucov]; rw [dite_eq_left hx]; exact Metric.mem_ball_self (hrx x hx))
      obtain ⟨s, hs_sub, hs_fin, hs⟩ := hK_cpt.elim_finite_subcover_image hUcov_open hUcov_cov
      have hs_ne : s.Nonempty := by
        obtain ⟨x, hx⟩ := hKne
        have hmem := hs hx
        simp only [Set.mem_iUnion] at hmem
        obtain ⟨y, hys, _⟩ := hmem
        exact ⟨y, hys⟩
      let rad : Euc 2 → ℝ := fun x => if hx : x ∈ K_arc then rx x hx else 1
      have hrad_pos : ∀ x ∈ s, 0 < rad x := fun x hx => by
        dsimp only [rad]; rw [dite_eq_left (hs_sub hx)]; exact hrx x (hs_sub hx)
      have hs_ne' : hs_fin.toFinset.Nonempty := by
        obtain ⟨y, hy⟩ := hs_ne; exact ⟨y, hs_fin.mem_toFinset.mpr hy⟩
      obtain ⟨x_m, hx_m', hmin_r'⟩ := hs_fin.toFinset.exists_min_image rad hs_ne'
      have hx_m : x_m ∈ s := hs_fin.mem_toFinset.mp hx_m'
      have hmin_r : ∀ y ∈ s, rad x_m ≤ rad y := fun y hy => hmin_r' y (hs_fin.mem_toFinset.mpr hy)
      refine ⟨V_s0, rad x_m, hVs0_open,
        Set.inter_subset_left.trans Set.inter_subset_left, hB_sub, hrad_pos x_m hx_m,
        Set.disjoint_left.mpr (fun _ hm => hm.1.2), ?_⟩
      rw [Set.disjoint_left]
      rintro _ ⟨_, ⟨⟨x, v⟩, ⟨hx, hv⟩, rfl⟩, rfl⟩ hmV
      have hmem_cov := hs hx
      simp only [Set.mem_iUnion] at hmem_cov
      obtain ⟨y, hys, hy_ball⟩ := hmem_cov
      have hyK : y ∈ K_arc := hs_sub hys
      dsimp only [Ucov] at hy_ball; rw [dite_eq_left hyK] at hy_ball
      have hr_le : rad x_m ≤ rx y hyK := by
        have := hmin_r y hys
        dsimp only [rad] at this; rwa [dite_eq_left hyK] at this
      have hp_mem : (x, v) ∈ Metric.ball y (rx y hyK) ×ˢ Metric.ball (0 : Euc 2) (rx y hyK) :=
        ⟨hy_ball, Metric.ball_subset_ball hr_le hv⟩
      have hgt : d0 / 2 < Metric.infDist (F.extMap (euc2ProdToEuc4 (x, v))) B := hrx_sub y hyK hp_mem
      have hlt : Metric.infDist (F.extMap (euc2ProdToEuc4 (x, v))) B < d0 / 2 := hmV.2
      linarith
    · refine ⟨V ∩ C_avoidᶜ, 1, hV_open.inter hC_cpt.isClosed.isOpen_compl, Set.inter_subset_left,
        fun m hm => ⟨hBV hm, fun hmC => Set.disjoint_left.mp hBC hm hmC⟩, zero_lt_one,
        Set.disjoint_left.mpr (fun _ hm => hm.2), ?_⟩
      have hKe : K_arc = ∅ := Set.not_nonempty_iff_eq_empty.mp hKne
      simp [hKe]
  · have hBe : B = ∅ := Set.not_nonempty_iff_eq_empty.mp hBne
    exact ⟨∅, 1, isOpen_empty, Set.empty_subset _, by simp [hBe], zero_lt_one, empty_disjoint _, disjoint_empty _⟩

end GuidingArcTubeIntoCap

section GuidingArcTubeMain

/-- Open-base variant of `align_disc_framing_locally`: preserves `{p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}`
(instead of only `handleInterior`), directly supplying `SmoothCap4D.open_disj_bdy` and open-base disjointness. -/
private lemma align_disc_framing_locally_openBase
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K}
    (D : CInfFramedDisc b)
    (hD_bij : ∀ p : StandardHandle, Function.Bijective
      (fderiv ℝ (chartAt Euc4 (D.extMap (handleToEuc4 p)) ∘ D.extMap) (handleToEuc4 p)))
    (x₀ : Euc 2) {R r_w : ℝ} (hR : 0 < R) (hr_w : 0 < r_w)
    (hball_open : Metric.ball x₀ R ⊆ OpenD2)
    (H : Euc 2 × Euc 2 → Euc 2 × Euc 2)
    (hH_cd : ContDiffOn ℝ ∞ H (Metric.ball x₀ (2 * R) ×ˢ Metric.ball 0 (2 * r_w)))
    (hH_core : ∀ x ∈ Metric.ball x₀ (2 * R), H (x, 0) = (x, 0))
    {a b_m c d : ℝ} (hdet : 0 < a * d - b_m * c)
    (hH_lin : ∀ v : Euc 2, fderiv ℝ (fun w : Euc 2 => (H (x₀, w)).2) 0 v =
      WithLp.toLp 2 ![a * v 0 + b_m * v 1, c * v 0 + d * v 1]) :
    ∃ (ρ_D σ_D : ℝ), 0 < ρ_D ∧ ρ_D < R / 6 ∧ 0 < σ_D ∧ σ_D ≤ 1 ∧ 2 * σ_D < r_w ∧
      ∀ η : ℝ, 0 < η → η ≤ σ_D →
        ∃ D_al : CInfFramedDisc b,
          D_al.core = D.core ∧
          (∀ p : StandardHandle, Function.Bijective
            (fderiv ℝ (chartAt Euc4 (D_al.extMap (handleToEuc4 p)) ∘ D_al.extMap) (handleToEuc4 p))) ∧
          (∀ x w : Euc 2, 5 * ρ_D ≤ ‖x - x₀‖ →
            D_al.extMap (euc2ProdToEuc4 (x, w)) = D.extMap (euc2ProdToEuc4 (x, w))) ∧
          (∀ x w : Euc 2, ‖x - x₀‖ ≤ ρ_D → ‖w‖ ^ 2 ≤ 2 →
            D_al.extMap (euc2ProdToEuc4 (x, w)) = D.extMap (euc2ProdToEuc4 (H (x, η • w)))) ∧
          Set.range D_al.framing ⊆ Set.range D.framing ∧
          D_al.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆
            D.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} := by
  obtain ⟨ρ_D, σ_D, hρ_pos, hρ_lt, hσ_pos, hσ_le1, hσ_rw, hinterp⟩ :=
    exists_3ring_framing_interp x₀ hR hr_w H hH_cd hH_core
      (gl2PosPath a b_m c d)
      (gl2PosPath_contDiff a b_m c d)
      (gl2PosPath_linear a b_m c d)
      (fun t ht v => gl2PosPath_zero_of_nonpos a b_m c d ht v)
      (fun t ht v => by rw [gl2PosPath_one_of_one_le hdet ht v, hH_lin v])
      (gl2PosPath_bijective hdet)
  refine ⟨ρ_D, σ_D, hρ_pos, hρ_lt, hσ_pos, hσ_le1, hσ_rw, fun η hη_pos hη_le => ?_⟩
  obtain ⟨Φ, hΦ_cd, hΦ_core, hΦ_out, hΦ_in, hΦ_bd, hΦ_bij⟩ := hinterp η hη_pos hη_le
  let Ψ : Euc4 → Euc4 := fun z => euc2ProdToEuc4 (Φ (euc4ToEuc2Prod z))
  have hΨ_cd : ContDiff ℝ ∞ Ψ := euc4ProdCLE.symm.contDiff.comp (hΦ_cd.comp euc4ProdCLE.contDiff)
  have hΨ_mem_SH : ∀ p : StandardHandle, ∃ q : StandardHandle,
      Ψ (handleToEuc4 p) = handleToEuc4 q ∧ ((p.1 : Euc2) ∈ OpenD2 → (q.1 : Euc2) ∈ OpenD2) := by
    intro p
    have hΦp : Ψ (handleToEuc4 p) = euc2ProdToEuc4 (Φ (p.1.1, p.2.1)) := by
      dsimp only [Ψ, handleToEuc4]; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    by_cases h5 : 5 * ρ_D ≤ ‖p.1.1 - x₀‖
    · exact ⟨p, by rw [hΦp, hΦ_out p.1.1 p.2.1 h5]; rfl, id⟩
    · push Not at h5
      have hp2 : ‖p.2.1‖ ≤ 1 := mem_closedBall_zero_iff.mp p.2.2
      have hbd := hΦ_bd p.1.1 p.2.1 h5.le hp2
      have h1_open : (Φ (p.1.1, p.2.1)).1 ∈ OpenD2 :=
        hball_open (Metric.ball_subset_ball (by linarith) hbd.1)
      have h1_cl : (Φ (p.1.1, p.2.1)).1 ∈ ClosedD2 := Metric.ball_subset_closedBall h1_open
      have h2_cl : (Φ (p.1.1, p.2.1)).2 ∈ ClosedD2 :=
        mem_closedBall_zero_iff.mpr (hbd.2.trans (max_le (by norm_num) hp2))
      exact ⟨(⟨(Φ (p.1.1, p.2.1)).1, h1_cl⟩, ⟨(Φ (p.1.1, p.2.1)).2, h2_cl⟩), hΦp, fun _ => h1_open⟩
  let extM : Euc4 → M := D.extMap ∘ Ψ
  have hext_sm : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ extM := D.contMDiff_extMap.comp hΨ_cd.contMDiff
  have hext_bij : ∀ p : StandardHandle,
      Function.Bijective (fderiv ℝ (chartAt Euc4 (extM (handleToEuc4 p)) ∘ extM) (handleToEuc4 p)) := by
    intro p
    obtain ⟨q, hq, _⟩ := hΨ_mem_SH p
    have hval : extM (handleToEuc4 p) = D.extMap (handleToEuc4 q) := by
      change D.extMap (Ψ (handleToEuc4 p)) = D.extMap (handleToEuc4 q); rw [hq]
    let c := chartAt Euc4 (extM (handleToEuc4 p))
    have hc_max : c ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ M := IsManifold.chart_mem_maximalAtlas _
    have hD_diff : DifferentiableAt ℝ (c ∘ D.extMap) (Ψ (handleToEuc4 p)) :=
      (contMDiffAt_iff_contDiffAt.mp
        (((contMDiffOn_of_mem_maximalAtlas hc_max).contMDiffAt (c.open_source.mem_nhds (mem_chart_source _ _))).comp
          (Ψ (handleToEuc4 p)) D.contMDiff_extMap.contMDiffAt)).differentiableAt (by simp)
    have hchain : fderiv ℝ (c ∘ extM) (handleToEuc4 p) =
        (fderiv ℝ (c ∘ D.extMap) (Ψ (handleToEuc4 p))).comp (fderiv ℝ Ψ (handleToEuc4 p)) :=
      fderiv_comp (handleToEuc4 p) hD_diff (hΨ_cd.differentiable (by simp) _)
    rw [hchain]
    have h1_bij : Function.Bijective (fderiv ℝ (c ∘ D.extMap) (Ψ (handleToEuc4 p))) := by
      rw [hq]; simpa [c, hval] using hD_bij q
    have h2_bij : Function.Bijective (fderiv ℝ Ψ (handleToEuc4 p)) := by
      have hΨ_fd : fderiv ℝ Ψ (handleToEuc4 p) =
          (euc4ProdCLE.symm : (Euc 2 × Euc 2) →L[ℝ] Euc4).comp
            ((fderiv ℝ Φ (p.1.1, p.2.1)).comp (euc4ProdCLE : Euc4 →L[ℝ] (Euc 2 × Euc 2))) := by
        have h1 := ((euc4ProdCLE.symm.hasFDerivAt.comp (handleToEuc4 p)
          (((hΦ_cd.differentiable (by simp) _).hasFDerivAt).comp (handleToEuc4 p) euc4ProdCLE.hasFDerivAt))).fderiv
        have hpeq : euc4ProdCLE (handleToEuc4 p) = (p.1.1, p.2.1) := euc4ToEuc2Prod_euc2ProdToEuc4 _
        rw [hpeq] at h1; exact h1
      rw [hΨ_fd]
      exact euc4ProdCLE.symm.bijective.comp
        ((hΦ_bij p.1.1 p.2.1 (mem_closedBall_zero_iff.mp p.2.2)).comp euc4ProdCLE.bijective)
    exact h1_bij.comp h2_bij
  have hrange_sub : Set.range (fun p : StandardHandle => extM (handleToEuc4 p)) ⊆ Set.range D.framing := by
    rintro _ ⟨p, rfl⟩
    obtain ⟨q, hq, _⟩ := hΨ_mem_SH p
    exact ⟨q, by change D.framing q = D.extMap (Ψ (handleToEuc4 p)); rw [hq, D.extMap_eq q]⟩
  have hhandle_cont : Continuous handleToEuc4 :=
    continuous_euc2ProdToEuc4.comp ((continuous_subtype_val.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd))
  have hhandle_inj : Function.Injective handleToEuc4 := fun p₁ p₂ hEq => by
    have h1 := congrArg euc4ToEuc2Prod hEq
    rw [handleToEuc4, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] at h1
    exact Prod.ext (Subtype.ext (congrArg Prod.fst h1)) (Subtype.ext (congrArg Prod.snd h1))
  let D_al : CInfFramedDisc b :=
    { framing := ⟨fun p => extM (handleToEuc4 p), hext_sm.continuous.comp hhandle_cont⟩
      agrees_boundary := fun p => by
        have hx1 : ‖p.1.1.1‖ = 1 := mem_sphere_zero_iff_norm.mp p.2
        have h5 : 5 * ρ_D ≤ ‖p.1.1.1 - x₀‖ := by
          by_contra hlt; push Not at hlt
          have hmem : p.1.1.1 ∈ OpenD2 := hball_open (by rw [Metric.mem_ball, dist_eq_norm]; linarith)
          rw [OpenD2, mem_ball_zero_iff] at hmem; linarith
        change D.extMap (euc2ProdToEuc4 (Φ (euc4ToEuc2Prod (handleToEuc4 p.1)))) = b.map p
        rw [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, hΦ_out p.1.1.1 p.1.2.1 h5]
        exact (D.extMap_eq p.1).trans (D.agrees_boundary p)
      disjoint_K := D.disjoint_K.mono_left hrange_sub
      locally_injective := fun p => by
        obtain ⟨U, hU, hU_inj⟩ := locally_inj_of_bijective_fderiv hext_sm.contMDiffAt (hext_bij p)
        refine ⟨handleToEuc4 ⁻¹' U, hhandle_cont.continuousAt.preimage_mem_nhds hU,
          fun p₁ hp₁ p₂ hp₂ hEq => hhandle_inj (hU_inj hp₁ hp₂ hEq)⟩
      extMap := extM
      contMDiff_extMap := hext_sm
      extMap_eq := fun _ => rfl }
  refine ⟨D_al, ?_, hext_bij, ?_, ?_, hrange_sub, ?_⟩
  · ext x
    change D.extMap (euc2ProdToEuc4 (Φ (euc4ToEuc2Prod (handleToEuc4 (x, ⟨0, _⟩))))) = D.core x
    rw [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, hΦ_core x.1]
    exact D.extMap_eq (x, ⟨0, mem_closedBall_self zero_le_one⟩)
  · intro x w hx
    change D.extMap (euc2ProdToEuc4 (Φ (euc4ToEuc2Prod (euc2ProdToEuc4 (x, w))))) = D.extMap (euc2ProdToEuc4 (x, w))
    rw [euc4ToEuc2Prod_euc2ProdToEuc4, hΦ_out x w hx]
  · intro x w hx hw
    change D.extMap (euc2ProdToEuc4 (Φ (euc4ToEuc2Prod (euc2ProdToEuc4 (x, w))))) = D.extMap (euc2ProdToEuc4 (H (x, η • w)))
    rw [euc4ToEuc2Prod_euc2ProdToEuc4, hΦ_in x w hx hw]
  · rintro _ ⟨p, hp_open, rfl⟩
    obtain ⟨q, hq, hq_open⟩ := hΨ_mem_SH p
    exact ⟨q, hq_open hp_open, by change D.framing q = D.extMap (Ψ (handleToEuc4 p)); rw [hq, D.extMap_eq q]⟩

set_option maxHeartbeats 2400000 in
/-- **Master Guiding-Arc Tubing into Punctured-Meridian + Contraction Cap (`disc_tube_along_guiding_arc_into_cap_4d`)**:
Pure `SmoothCap4D`-only counterpart of `disc_tube_along_guiding_arc_4d` (zero `CInfFramedSphere` / `π₂(M)`!).
Given a guiding disc `F`, a target cap `D : SmoothCap4D b_D` hitting `F` transversely at `(y_D, x_start)`,
and a meridian+contraction pair `(D_merid, D_contr : SmoothCap4D b_merid)` where `D_merid` is embedded and
hits `F` transversely at `(0, x_end)` and `D_contr` is transverse/finite/triple-free/balanced:
produces a regular tubed disc `D' : CInfFramedDisc b_D` together with exact 3-zone core formulas,
exact 5-ring Zone-3 decomposition, global tube disjointness, and the EXACT orientation-sign identity
`(if flip_b then -1 else 1) = manifoldTransverseSign4D orient F D x_start y_D * manifoldTransverseSign4D orient F D_merid x_end 0`! -/
theorem disc_tube_along_guiding_arc_into_cap_4d
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (orient : SmoothOrientation4D M)
    {K : Set M} {b_F b_D b_merid : FramedDiskBoundary M K}
    (F : CInfFramedDisc b_F)
    (hF_bij : ∀ p : StandardHandle, Function.Bijective
      (fderiv ℝ (chartAt Euc4 (F.extMap (handleToEuc4 p)) ∘ F.extMap) (handleToEuc4 p)))
    (D : SmoothCap4D b_D)
    (D_merid : SmoothCap4D b_merid) (hM_inj : Function.Injective D_merid.disc.framing)
    (D_contr : SmoothCap4D b_merid)
    (hC_disj_M : Disjoint (D_contr.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
      (D_merid.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}))
    (hC_transv : ∀ x y : ClosedD2, x ≠ y → D_contr.disc.core x = D_contr.disc.core y →
      manifoldTransverseSign4D orient (discCoreMap4D D_contr.disc) (discCoreMap4D D_contr.disc) x.1 y.1 ≠ 0)
    (hC_fin : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ D_contr.disc.core p.1 = D_contr.disc.core p.2}.Finite)
    (hC_nt : ∀ x y z : ClosedD2, x ≠ y → x ≠ z → y ≠ z →
      D_contr.disc.core x = D_contr.disc.core y → D_contr.disc.core x ≠ D_contr.disc.core z)
    (hC_bal : discSelfInterSignSum orient D_contr.disc = 0)
    {x_start x_end : Euc 2} (hx_start : x_start ∈ OpenD2) (hx_end : x_end ∈ OpenD2) (hx_ne : x_start ≠ x_end)
    {Z : Set (Euc 2)} (hZ_fin : Z.Finite) (hx_start_Z : x_start ∉ Z) (hx_end_Z : x_end ∉ Z)
    {y_D : Euc 2} (hy_D : y_D ∈ OpenD2)
    (hDF_eq : discCoreMap4D D.disc y_D = discCoreMap4D F x_start)
    (hDF_transv : manifoldTransverseSign4D orient (discCoreMap4D D.disc) (discCoreMap4D F) y_D x_start ≠ 0)
    (hMF_eq : discCoreMap4D D_merid.disc 0 = discCoreMap4D F x_end)
    (hMF_transv : manifoldTransverseSign4D orient (discCoreMap4D F) (discCoreMap4D D_merid.disc) x_end 0 ≠ 0)
    (hF_arc_inj : ∀ x₁ x₂ : Euc 2, x₁ ∈ OpenD2 \ Z → x₂ ∈ OpenD2 \ Z → discCoreMap4D F x₁ = discCoreMap4D F x₂ → x₁ = x₂)
    (hF_no_self : ∀ x₁ ∈ OpenD2 \ Z, ∀ x₂ : ClosedD2, F.core x₂ = discCoreMap4D F x₁ → x₂.1 = x₁)
    (hD_avoid_arc : ∀ x : ClosedD2, D.disc.core x ∈ discCoreMap4D F '' (OpenD2 \ Z) → x.1 = y_D)
    (hM_only : ∀ w : ClosedD2, D_merid.disc.core w ∈ discCoreMap4D F '' (OpenD2 \ Z) → w.1 = 0)
    (hM_col_avoid_arc : Disjoint (D_merid.disc.framing '' {p : StandardHandle | 2 / 3 ≤ ‖(p.1 : Euc2)‖})
      (discCoreMap4D F '' (OpenD2 \ Z)))
    (hC_avoid_arc : Disjoint (Set.range D_contr.disc.core) (discCoreMap4D F '' (OpenD2 \ Z)))
    (V_seam : Set M) (hVseam_open : IsOpen V_seam)
    (hVseam_bdy : Set.range b_merid.map ⊆ V_seam) (hVseam_K : Disjoint V_seam K)
    (hBdy_avoid_arc : Disjoint (Set.range b_merid.map) (discCoreMap4D F '' (OpenD2 \ Z)))
    {C_avoid : Set M} (hC_cpt : IsCompact C_avoid)
    (hC_disj : Disjoint (discCoreMap4D F '' (OpenD2 \ Z)) C_avoid)
    (hBdy_avoid_C : Disjoint (Set.range b_merid.map) C_avoid)
    {r_tube_max ρ_cap : ℝ} (hr_tube_max : 0 < r_tube_max) (hρ_cap : 0 < ρ_cap) :
    ∃ (D' : CInfFramedDisc b_D) (flip_b : Bool) (D_cz : SmoothCap4D (b_merid.flipU flip_b))
      (F_cap : Euc4 → M) (ρ₀ δ_s r_in r_out : ℝ) (K_arc : Set (Euc 2)) (U_tube V_s0 : Set M),
      0 < ρ₀ ∧ ρ₀ ≤ min ρ_cap (1 / 4) ∧ Metric.closedBall y_D ρ₀ ⊆ OpenD2 ∧
      0 < δ_s ∧ δ_s ≤ 1 / 8 ∧
      0 < r_in ∧ r_in < r_out ∧ r_out ≤ min 1 r_tube_max ∧
      IsCompact K_arc ∧ K_arc ⊆ OpenD2 \ Z ∧ x_start ∈ K_arc ∧ x_end ∈ K_arc ∧
      U_tube ⊆ F.extMap '' (euc2ProdToEuc4 '' (K_arc ×ˢ Metric.ball (0 : Euc 2) r_out)) ∧
      Disjoint (F.extMap '' (euc2ProdToEuc4 '' (K_arc ×ˢ Metric.ball (0 : Euc 2) r_out))) C_avoid ∧
      IsOpen V_s0 ∧ V_s0 ⊆ V_seam ∧ Set.range b_merid.map ⊆ V_s0 ∧ Disjoint V_s0 C_avoid ∧ Disjoint U_tube V_s0 ∧
      ((if flip_b then (-1 : ℤ) else 1) =
        manifoldTransverseSign4D orient (discCoreMap4D F) (discCoreMap4D D.disc) x_start y_D *
          manifoldTransverseSign4D orient (discCoreMap4D F) (discCoreMap4D D_merid.disc) x_end 0) ∧
      Set.range D_cz.disc.framing = Set.range D_contr.disc.framing ∧
      Set.range D_cz.disc.core = Set.range D_contr.disc.core ∧
      (∀ x y : ClosedD2, x ≠ y → D_cz.disc.core x = D_cz.disc.core y →
        ‖(x : Euc2)‖ < 1 / 2 ∧ ‖(y : Euc2)‖ < 1 / 2 ∧
        manifoldTransverseSign4D orient (discCoreMap4D D_cz.disc) (discCoreMap4D D_cz.disc) x.1 y.1 ≠ 0) ∧
      {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ D_cz.disc.core p.1 = D_cz.disc.core p.2}.Finite ∧
      (∀ x y z : ClosedD2, x ≠ y → x ≠ z → y ≠ z →
        D_cz.disc.core x = D_cz.disc.core y → D_cz.disc.core x ≠ D_cz.disc.core z) ∧
      discSelfInterSignSum orient D_cz.disc = 0 ∧
      (∀ p : StandardHandle, Function.Bijective
        (fderiv ℝ (chartAt Euc4 (D'.extMap (handleToEuc4 p)) ∘ D'.extMap) (handleToEuc4 p))) ∧
      (∀ x : ClosedD2, ρ₀ ≤ ‖(x : Euc 2) - y_D‖ → D'.core x = D.disc.core x) ∧
      (∀ x : Euc 2, x ∈ OpenD2 → ρ₀ < ‖x - y_D‖ → discCoreMap4D D' =ᶠ[𝓝 x] discCoreMap4D D.disc) ∧
      (∀ x : ClosedD2, ‖(x : Euc 2) - y_D‖ < 1 / 2 * ρ₀ →
        D'.core x = F_cap (euc2ProdToEuc4 ((ρ₀ / 2)⁻¹ • ((x : Euc 2) - y_D), 0))) ∧
      (∀ x : ClosedD2, ‖(x : Euc 2) - y_D‖ ≤ (1 - δ_s) * (1 / 2 * ρ₀ ^ 2) →
        D'.core x = discCoreMap4D D_cz.disc (ρ₀⁻¹ • ((ρ₀ / 2)⁻¹ • ((x : Euc 2) - y_D)))) ∧
      (∀ x : Euc 2, ‖x - y_D‖ < (1 - δ_s) * (1 / 2 * ρ₀ ^ 2) →
        discCoreMap4D D' =ᶠ[𝓝 x] fun q => discCoreMap4D D_cz.disc (ρ₀⁻¹ • ((ρ₀ / 2)⁻¹ • (q - y_D)))) ∧
      (∀ x : ClosedD2, (1 - δ_s) * (1 / 2 * ρ₀ ^ 2) ≤ ‖(x : Euc 2) - y_D‖ → ‖(x : Euc 2) - y_D‖ ≤ 1 / 2 * ρ₀ ^ 2 →
        D'.core x ∈ V_s0) ∧
      (∀ x : ClosedD2, 1 / 2 * ρ₀ ^ 2 ≤ ‖(x : Euc 2) - y_D‖ → ‖(x : Euc 2) - y_D‖ ≤ 5 / 8 * ρ₀ ^ 2 →
        D'.core x ∈ D_merid.disc.framing '' {p : StandardHandle | 2 / 3 ≤ ‖(p.1 : Euc2)‖}) ∧
      (∀ x : ClosedD2, 5 / 8 * ρ₀ ^ 2 ≤ ‖(x : Euc 2) - y_D‖ → ‖(x : Euc 2) - y_D‖ < 1 / 2 * ρ₀ →
        D'.core x = discCoreMap4D D_merid.disc (flipEuc2 flip_b (ρ₀ • circleInv2D ((ρ₀ / 2)⁻¹ • ((x : Euc 2) - y_D))))) ∧
      (∀ x : Euc 2, 5 / 8 * ρ₀ ^ 2 < ‖x - y_D‖ → ‖x - y_D‖ < 1 / 2 * ρ₀ →
        discCoreMap4D D' =ᶠ[𝓝 x] fun q =>
          discCoreMap4D D_merid.disc (flipEuc2 flip_b (ρ₀ • circleInv2D ((ρ₀ / 2)⁻¹ • (q - y_D))))) ∧
      Set.InjOn D'.core {x : ClosedD2 | 1 / 4 * ρ₀ ^ 2 ≤ ‖(x : Euc 2) - y_D‖ ∧ ‖(x : Euc 2) - y_D‖ < 1 / 2 * ρ₀} ∧
      Disjoint (D'.core '' {x : ClosedD2 | ‖(x : Euc 2) - y_D‖ < 1 / 4 * ρ₀ ^ 2})
        (D'.core '' {x : ClosedD2 | 1 / 4 * ρ₀ ^ 2 ≤ ‖(x : Euc 2) - y_D‖ ∧ ‖(x : Euc 2) - y_D‖ < 1 / 2 * ρ₀}) ∧
      Set.InjOn D'.core {x : ClosedD2 | 1 / 2 * ρ₀ ≤ ‖(x : Euc 2) - y_D‖ ∧ ‖(x : Euc 2) - y_D‖ < ρ₀} ∧
      (∀ x : ClosedD2, 1 / 2 * ρ₀ ≤ ‖(x : Euc 2) - y_D‖ → ‖(x : Euc 2) - y_D‖ < ρ₀ → D'.core x ∈ U_tube) ∧
      (∀ x₁ x₂ : ClosedD2, 1 / 2 * ρ₀ ≤ ‖(x₁ : Euc 2) - y_D‖ → ‖(x₁ : Euc 2) - y_D‖ < ρ₀ →
        ρ₀ ≤ ‖(x₂ : Euc 2) - y_D‖ → D'.core x₁ ≠ D.disc.core x₂) ∧
      (∀ x₁ x₂ : ClosedD2, 1 / 2 * ρ₀ ≤ ‖(x₁ : Euc 2) - y_D‖ → ‖(x₁ : Euc 2) - y_D‖ < ρ₀ →
        ‖(x₂ : Euc 2) - y_D‖ < 1 / 2 * ρ₀ → D'.core x₁ ≠ D'.core x₂) ∧
      (∀ x₁ x₂ : ClosedD2, 1 / 2 * ρ₀ ≤ ‖(x₁ : Euc 2) - y_D‖ → ‖(x₁ : Euc 2) - y_D‖ < ρ₀ →
        D'.core x₁ ≠ F.core x₂) ∧
      Set.range D'.framing ⊆ Set.range D.disc.framing ∪ U_tube ∪ Set.range D_contr.disc.framing ∪
        Set.range D_merid.disc.framing ∪ V_s0 ∧
      D'.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆
        D.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ∪ U_tube ∪ Set.range D_contr.disc.framing ∪
        Set.range D_merid.disc.framing ∪ V_s0 ∧
      (∃ R_col : ℝ, R_col < 1 ∧ ∀ p : StandardHandle, R_col ≤ ‖(p.1 : Euc2)‖ →
        D'.framing p = D.disc.framing p) := by
  classical
  let _ : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let _ : CompactSpace StandardHandle := inferInstance
  -- Step 1: Guiding arc `Φ_arc` on `F`
  obtain ⟨Φ_arc, Φ_arc_inv, δ_s_raw, r_t_raw, hδ_s_raw, hr_t_raw, hΦa_cd, hΦainv_cd, hΦa_linv, hΦa_rinv, hΦa_0, hΦa_1, hΦa_rect_raw⟩ :=
    exists_poly_guiding_arc_in_openD2 hx_start hx_end hx_ne hZ_fin hx_start_Z hx_end_Z
  set δ_arc : ℝ := δ_s_raw / 2
  set r_t : ℝ := r_t_raw / 2
  have hδ_arc : 0 < δ_arc := by positivity
  have hr_t : 0 < r_t := by positivity
  have hδ_half : δ_arc = δ_s_raw / 2 := rfl
  have hr_half : r_t = r_t_raw / 2 := rfl
  have hΦa_rect : ∀ u : Euc 2, u 0 ∈ Set.Icc (-δ_arc) (1 + δ_arc) → |u 1| ≤ r_t → Φ_arc u ∈ OpenD2 ∧ Φ_arc u ∉ Z :=
    fun u hu0 hu1 => hΦa_rect_raw u ⟨by linarith only [hu0.1, hδ_half, hδ_s_raw], by linarith only [hu0.2, hδ_half, hδ_s_raw]⟩ (by linarith only [hu1, hr_half, hr_t_raw])
  have hΦa_bij : ∀ u : Euc 2, Function.Bijective (fderiv ℝ Φ_arc u) := fun u => by
    have hcomp : Φ_arc_inv ∘ Φ_arc = id := funext hΦa_linv
    have hc := fderiv_comp u (hΦainv_cd.differentiable (by simp) _) (hΦa_cd.differentiable (by simp) _)
    rw [hcomp, fderiv_id] at hc
    have hinj : Function.Injective (fderiv ℝ Φ_arc u).toLinearMap := fun v₁ v₂ hv => by
      have h1 := congrArg (fun f : Euc 2 →L[ℝ] Euc 2 => f v₁) hc
      have h2 := congrArg (fun f : Euc 2 →L[ℝ] Euc 2 => f v₂) hc
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h1 h2
      have hv' : fderiv ℝ Φ_arc u v₁ = fderiv ℝ Φ_arc u v₂ := hv
      rw [h1, h2, hv']
    exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  -- Step 2: Local chart `e_D` of `D.disc.extMap` around `(y_D, 0)`
  obtain ⟨r_D, e_D, hr_D_pos, hr_D_half, h2rD_open, heD_max, heD_tgt, heD_src, heD_inv⟩ :=
    disc_local_core_chart_4d D.disc D.bij_fderiv hy_D
  -- Step 3: Pick `flip_t : Bool` so `D_v (e_D (F.core (Φ_arc (flip_t v)))).2 |_0` has `det > 0`
  have h0_euc2 : (WithLp.toLp 2 ![(0 : ℝ), 0] : Euc 2) = 0 := by ext i; fin_cases i <;> rfl
  have hΦa_0' : Φ_arc 0 = x_start := by rw [← h0_euc2]; exact hΦa_0
  have hF_core_sm : ContMDiff (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ (discCoreMap4D F) :=
    F.contMDiff_extMap.comp (euc4ProdCLE.symm.contDiff.comp (contDiff_id.prodMk contDiff_const)).contMDiff
  have hD_core_sm : ContMDiff (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ (discCoreMap4D D.disc) :=
    D.disc.contMDiff_extMap.comp (euc4ProdCLE.symm.contDiff.comp (contDiff_id.prodMk contDiff_const)).contMDiff
  have hM_core_sm : ContMDiff (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ (discCoreMap4D D_merid.disc) :=
    D_merid.disc.contMDiff_extMap.comp (euc4ProdCLE.symm.contDiff.comp (contDiff_id.prodMk contDiff_const)).contMDiff
  have hF_diff_at : ∀ x : Euc 2, DifferentiableAt ℝ (chartAt Euc4 (discCoreMap4D F x) ∘ discCoreMap4D F) x := fun x => by
    let c := chartAt Euc4 (discCoreMap4D F x)
    exact (contMDiffAt_iff_contDiffAt.mp
      (((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
        (c.open_source.mem_nhds (mem_chart_source _ _))).comp x hF_core_sm.contMDiffAt)).differentiableAt (by simp)
  have hD_diff_at : ∀ x : Euc 2, DifferentiableAt ℝ (chartAt Euc4 (discCoreMap4D D.disc x) ∘ discCoreMap4D D.disc) x := fun x => by
    let c := chartAt Euc4 (discCoreMap4D D.disc x)
    exact (contMDiffAt_iff_contDiffAt.mp
      (((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
        (c.open_source.mem_nhds (mem_chart_source _ _))).comp x hD_core_sm.contMDiffAt)).differentiableAt (by simp)
  have hM_diff_at : ∀ x : Euc 2, DifferentiableAt ℝ (chartAt Euc4 (discCoreMap4D D_merid.disc x) ∘ discCoreMap4D D_merid.disc) x := fun x => by
    let c := chartAt Euc4 (discCoreMap4D D_merid.disc x)
    exact (contMDiffAt_iff_contDiffAt.mp
      (((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
        (c.open_source.mem_nhds (mem_chart_source _ _))).comp x hM_core_sm.contMDiffAt)).differentiableAt (by simp)
  have hFD_tr_arc : manifoldTransverseSign4D orient (discCoreMap4D F ∘ Φ_arc) (discCoreMap4D D.disc) 0 y_D ≠ 0 := by
    have hcomp := manifoldTransverseSign4D_comp_diffeo_left orient (α := discCoreMap4D F) (β := discCoreMap4D D.disc)
      (h := Φ_arc) (x := 0) (y := y_D) (hΦa_0' ▸ hF_diff_at x_start) (hΦa_cd.differentiable (by simp) 0)
      (det_ne_zero_of_bijective_euc2 (hΦa_bij 0))
    rw [hcomp, hΦa_0', manifoldTransverseSign4D_swap orient hDF_eq]
    intro h0; apply hDF_transv
    rcases mul_eq_zero.mp h0 with h1 | h2
    · split_ifs at h1; all_goals norm_num at h1
    · exact h2
  have hFa_mem_eD : discCoreMap4D F (Φ_arc 0) ∈ e_D.source := by
    rw [hΦa_0', ← hDF_eq, heD_src, heD_tgt]
    exact ⟨euc2ProdToEuc4 (y_D, 0), ⟨(y_D, 0), ⟨Metric.mem_ball_self hr_D_pos, Metric.mem_ball_self hr_D_pos⟩, rfl⟩, rfl⟩
  have hD_horiz_eD : ∀ᶠ a in 𝓝 y_D, e_D (discCoreMap4D D.disc a) = euc2ProdToEuc4 (a, 0) := by
    filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr_D_pos)] with a ha
    exact (heD_inv a 0 (by rwa [Metric.mem_ball, dist_eq_norm] at ha) (by simpa using hr_D_pos)).2
  have hFa_eD_cd : ContDiffAt ℝ ∞ (e_D ∘ (discCoreMap4D F ∘ Φ_arc)) 0 :=
    contMDiffAt_iff_contDiffAt.mp <|
      ((contMDiffOn_of_mem_maximalAtlas heD_max).contMDiffAt (e_D.open_source.mem_nhds hFa_mem_eD)).comp 0
        (hF_core_sm.comp hΦa_cd.contMDiff).contMDiffAt
  have hL_D_bij : Function.Bijective (fderiv ℝ (fun v : Euc 2 => (euc4ToEuc2Prod (e_D (discCoreMap4D F (Φ_arc v)))).2) 0) :=
    transverse_chart_normal_fderiv_bijective orient e_D heD_max
      (by rw [hΦa_0']; exact hDF_eq.symm) hFa_mem_eD hD_horiz_eD hFa_eD_cd
      (hF_core_sm.continuous.comp hΦa_cd.continuous).continuousAt hD_core_sm.continuous.continuousAt hFD_tr_arc
  obtain ⟨flip_t, a_D, b_D, c_D, d_D, hdet_D, hLD_mat⟩ := exists_flip_pos_det_2d _ hL_D_bij
  let Φ_fl : Euc 2 → Euc 2 := Φ_arc ∘ flipEuc2 flip_t
  let Φ_fl_inv : Euc 2 → Euc 2 := flipEuc2 flip_t ∘ Φ_arc_inv
  have hΦfl_cd : ContDiff ℝ ∞ Φ_fl := hΦa_cd.comp (flipEuc2_contDiff flip_t)
  have hΦfl_linv : ∀ u, Φ_fl_inv (Φ_fl u) = u := fun u => by
    dsimp only [Φ_fl, Φ_fl_inv, Function.comp_apply]; rw [hΦa_linv, flipEuc2_involutive]
  have hΦfl_bij : ∀ u, Function.Bijective (fderiv ℝ Φ_fl u) := fun u => by
    have hc := fderiv_comp u (hΦa_cd.differentiable (by simp) _) ((flipEuc2_contDiff flip_t).differentiable (by simp) _)
    have hfl_fd : fderiv ℝ (flipEuc2 flip_t) u = (flipEuc2CLE flip_t : Euc 2 →L[ℝ] Euc 2) :=
      (flipEuc2CLE flip_t).hasFDerivAt.fderiv
    rw [hc, hfl_fd]
    exact (hΦa_bij _).comp (flipEuc2CLE flip_t).bijective
  have hΦfl_0 : Φ_fl 0 = x_start := by dsimp only [Φ_fl, Function.comp_apply]; rw [flipEuc2_zero, hΦa_0']
  have hΦfl_1 : Φ_fl (WithLp.toLp 2 ![1, 0]) = x_end := by
    dsimp only [Φ_fl, Function.comp_apply]; rw [flipEuc2_e0]; exact hΦa_1
  have hΦfl_rect : ∀ u : Euc 2, u 0 ∈ Set.Icc (-δ_arc) (1 + δ_arc) → |u 1| ≤ r_t → Φ_fl u ∈ OpenD2 ∧ Φ_fl u ∉ Z :=
    fun u hu0 hu1 => hΦa_rect (flipEuc2 flip_t u) (by rwa [flipEuc2_apply0]) (by rwa [flipEuc2_abs1])
  -- Step 4: Build `e_box_raw`, pick `flip_F` for `α₀`, build `e_box`, pick `flip_b` for `α₁`, and prove the EXACT `flip_b` sign identity!
  let R_arc : Set (Euc 2) := {u : Euc 2 | u 0 ∈ Set.Icc (-δ_arc) (1 + δ_arc) ∧ |u 1| ≤ r_t}
  have hR_arc_cpt : IsCompact R_arc := by
    have hEq : R_arc = (EuclideanSpace.equiv (Fin 2) ℝ).symm ''
        (Set.pi Set.univ fun i : Fin 2 => if i = 0 then Set.Icc (-δ_arc) (1 + δ_arc) else Set.Icc (-r_t) r_t) := by
      ext u; constructor
      · intro hu; refine ⟨fun i => u i, fun i _ => ?_, by ext i; rfl⟩
        fin_cases i
        · simpa using hu.1
        · simpa [abs_le] using hu.2
      · rintro ⟨f, hf, rfl⟩; exact ⟨by simpa using hf 0 trivial, by simpa [abs_le] using hf 1 trivial⟩
    rw [hEq]
    refine (isCompact_univ_pi fun i => ?_).image (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous
    fin_cases i <;> exact isCompact_Icc
  let K_arc : Set (Euc 2) := Φ_fl '' R_arc
  let R_outer : Set (Euc 2) := {u : Euc 2 | u 0 ∈ Set.Icc (-δ_s_raw) (1 + δ_s_raw) ∧ |u 1| ≤ r_t_raw}
  have hR_outer_cpt : IsCompact R_outer := by
    have hEq : R_outer = (EuclideanSpace.equiv (Fin 2) ℝ).symm ''
        (Set.pi Set.univ fun i : Fin 2 => if i = 0 then Set.Icc (-δ_s_raw) (1 + δ_s_raw) else Set.Icc (-r_t_raw) r_t_raw) := by
      ext u; constructor
      · intro hu; refine ⟨fun i => u i, fun i _ => ?_, by ext i; rfl⟩
        fin_cases i
        · simpa using hu.1
        · simpa [abs_le] using hu.2
      · rintro ⟨f, hf, rfl⟩; exact ⟨by simpa using hf 0 trivial, by simpa [abs_le] using hf 1 trivial⟩
    rw [hEq]
    refine (isCompact_univ_pi fun i => ?_).image (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous
    fin_cases i <;> exact isCompact_Icc
  let K_outer : Set (Euc 2) := Φ_fl '' R_outer
  have hK_outer_cpt : IsCompact K_outer := hR_outer_cpt.image hΦfl_cd.continuous
  have hK_outer_sub : K_outer ⊆ OpenD2 \ Z := by
    rintro _ ⟨u, hu, rfl⟩
    exact hΦa_rect_raw (flipEuc2 flip_t u) (by rw [flipEuc2_apply0]; exact hu.1) (by rw [flipEuc2_abs1]; exact hu.2)
  have hK_arc_cpt : IsCompact K_arc := hR_arc_cpt.image hΦfl_cd.continuous
  have hK_arc_sub_outer : K_arc ⊆ K_outer := by
    rintro _ ⟨u, hu, rfl⟩
    exact ⟨u, ⟨⟨by linarith only [hu.1.1, hδ_half, hδ_s_raw], by linarith only [hu.1.2, hδ_half, hδ_s_raw]⟩, by linarith only [hu.2, hr_half, hr_t_raw]⟩, rfl⟩
  have hK_arc_sub : K_arc ⊆ OpenD2 \ Z := hK_arc_sub_outer.trans hK_outer_sub
  obtain ⟨r_v0_raw, hr_v0_raw_pos, hr_v0_raw_le_half, hr_v0_outer_inj_raw⟩ :=
    disc_extMap_injOn_compact_core_nbhd F hK_outer_cpt (fun x hx => (hK_outer_sub hx).1)
      (fun x₁ hx₁ x₂ hx₂ hEq => hF_arc_inj x₁ x₂ (hK_outer_sub hx₁) (hK_outer_sub hx₂) hEq)
  have hr_v0_outer_inj : Set.InjOn (fun p : Euc 2 × Euc 2 => F.extMap (euc2ProdToEuc4 p)) (K_outer ×ˢ Metric.ball (0 : Euc 2) r_v0_raw) :=
    fun p₁ hp₁ p₂ hp₂ hEq => by
      have h := hr_v0_outer_inj_raw p₁.1 hp₁.1 p₂.1 hp₂.1 p₁.2 p₂.2
        (mem_ball_zero_iff.mp hp₁.2) (mem_ball_zero_iff.mp hp₂.2) hEq
      exact Prod.ext h.1 h.2
  have hr_v0_inj : Set.InjOn (fun p : Euc 2 × Euc 2 => F.extMap (euc2ProdToEuc4 p)) (K_arc ×ˢ Metric.ball (0 : Euc 2) r_v0_raw) :=
    hr_v0_outer_inj.mono (Set.prod_mono_left hK_arc_sub_outer)
  set r_v0 : ℝ := min r_v0_raw r_tube_max
  have hr_v0_pos : 0 < r_v0 := lt_min hr_v0_raw_pos hr_tube_max
  have hr_v0_lt1 : r_v0 < 1 := lt_of_le_of_lt ((min_le_left _ _).trans hr_v0_raw_le_half) (by norm_num)
  let U_box_euc4 : Set Euc4 := {z : Euc4 | -δ_arc < z 0 ∧ z 0 < 1 + δ_arc ∧ |z 1| < r_t ∧ ‖(euc4ToEuc2Prod z).2‖ < r_v0}
  have hU_box_open : IsOpen U_box_euc4 :=
    (isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).continuous).inter
      ((isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).continuous continuous_const).inter
      ((isOpen_lt ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).continuous.abs) continuous_const).inter
      (isOpen_lt (continuous_snd.comp continuous_euc4ToEuc2Prod).norm continuous_const)))
  have hU_box_conv : Convex ℝ U_box_euc4 := fun z₁ hz₁ z₂ hz₂ a b ha hb hab => by
    have hcomb : ∀ u₁ u₂ c : ℝ, u₁ < c → u₂ < c → a * u₁ + b * u₂ < c := fun u₁ u₂ c h1 h2 => by
      have h3 : a * c + b * c = c := by rw [← add_mul, hab, one_mul]
      rcases eq_or_lt_of_le ha with ha0 | ha_pos
      · rw [← ha0, zero_add] at hab; rw [← ha0, zero_mul, zero_add, hab, one_mul]; exact h2
      · have h1' : 0 < a * (c - u₁) := mul_pos ha_pos (sub_pos.mpr h1)
        have h2' : 0 ≤ b * (c - u₂) := mul_nonneg hb (sub_nonneg.mpr h2.le)
        linarith
    have hcomb_gt : ∀ u₁ u₂ c : ℝ, c < u₁ → c < u₂ → c < a * u₁ + b * u₂ := fun u₁ u₂ c h1 h2 => by
      have h3 : a * c + b * c = c := by rw [← add_mul, hab, one_mul]
      rcases eq_or_lt_of_le ha with ha0 | ha_pos
      · rw [← ha0, zero_add] at hab; rw [← ha0, zero_mul, zero_add, hab, one_mul]; exact h2
      · have h1' : 0 < a * (u₁ - c) := mul_pos ha_pos (sub_pos.mpr h1)
        have h2' : 0 ≤ b * (u₂ - c) := mul_nonneg hb (sub_nonneg.mpr h2.le)
        linarith
    refine ⟨?_, ?_, ?_, ?_⟩
    · change -δ_arc < a * z₁ 0 + b * z₂ 0; exact hcomb_gt _ _ _ hz₁.1 hz₂.1
    · change a * z₁ 0 + b * z₂ 0 < 1 + δ_arc; exact hcomb _ _ _ hz₁.2.1 hz₂.2.1
    · change |a * z₁ 1 + b * z₂ 1| < r_t
      calc |a * z₁ 1 + b * z₂ 1| ≤ |a * z₁ 1| + |b * z₂ 1| := abs_add_le _ _
        _ = a * |z₁ 1| + b * |z₂ 1| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
        _ < r_t := hcomb _ _ _ hz₁.2.2.1 hz₂.2.2.1
    · change ‖euc4SndCLM (a • z₁ + b • z₂)‖ < r_v0
      rw [map_add, map_smul, map_smul]
      calc ‖a • euc4SndCLM z₁ + b • euc4SndCLM z₂‖
          ≤ ‖a • euc4SndCLM z₁‖ + ‖b • euc4SndCLM z₂‖ := norm_add_le _ _
        _ = a * ‖(euc4ToEuc2Prod z₁).2‖ + b * ‖(euc4ToEuc2Prod z₂).2‖ := by
            rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg ha, abs_of_nonneg hb]; rfl
        _ < r_v0 := hcomb _ _ _ hz₁.2.2.2 hz₂.2.2.2
  have hbuild_box : ∀ fb : Bool,
      let Ξ : Euc4 → M := fun z => F.extMap (euc2ProdToEuc4 (Φ_fl (euc4ToEuc2Prod z).1, flipEuc2 fb (euc4ToEuc2Prod z).2))
      ∃ e : OpenPartialHomeomorph M Euc4,
        e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ M ∧
        e.source = Ξ '' U_box_euc4 ∧ e.target = U_box_euc4 ∧
        (∀ z ∈ U_box_euc4, e.symm z = Ξ z) ∧ (∀ z ∈ U_box_euc4, e (Ξ z) = z) := by
    intro fb Ξ
    let T_box : Euc4 → Euc4 := fun z => euc2ProdToEuc4 (Φ_fl (euc4ToEuc2Prod z).1, flipEuc2 fb (euc4ToEuc2Prod z).2)
    have hT_cd : ContDiff ℝ ∞ T_box :=
      euc4ProdCLE.symm.contDiff.comp
        ((hΦfl_cd.comp (contDiff_fst.comp euc4ProdCLE.contDiff)).prodMk
          ((flipEuc2_contDiff fb).comp (contDiff_snd.comp euc4ProdCLE.contDiff)))
    have hΞ_sm : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Ξ := F.contMDiff_extMap.comp hT_cd.contMDiff
    have hΞ_inj : Set.InjOn Ξ U_box_euc4 := by
      intro z₁ hz₁ z₂ hz₂ hEq
      have h1_mem : (Φ_fl (euc4ToEuc2Prod z₁).1, flipEuc2 fb (euc4ToEuc2Prod z₁).2) ∈ K_arc ×ˢ Metric.ball (0 : Euc 2) r_v0_raw :=
        ⟨⟨(euc4ToEuc2Prod z₁).1, ⟨⟨hz₁.1.le, hz₁.2.1.le⟩, hz₁.2.2.1.le⟩, rfl⟩,
          by rw [mem_ball_zero_iff, flipEuc2_norm]; exact hz₁.2.2.2.trans_le (min_le_left _ _)⟩
      have h2_mem : (Φ_fl (euc4ToEuc2Prod z₂).1, flipEuc2 fb (euc4ToEuc2Prod z₂).2) ∈ K_arc ×ˢ Metric.ball (0 : Euc 2) r_v0_raw :=
        ⟨⟨(euc4ToEuc2Prod z₂).1, ⟨⟨hz₂.1.le, hz₂.2.1.le⟩, hz₂.2.2.1.le⟩, rfl⟩,
          by rw [mem_ball_zero_iff, flipEuc2_norm]; exact hz₂.2.2.2.trans_le (min_le_left _ _)⟩
      have hp_eq := hr_v0_inj h1_mem h2_mem hEq
      have ha_eq : (euc4ToEuc2Prod z₁).1 = (euc4ToEuc2Prod z₂).1 := by
        have := congrArg Φ_fl_inv (congrArg Prod.fst hp_eq); rwa [hΦfl_linv, hΦfl_linv] at this
      have hb_eq : (euc4ToEuc2Prod z₁).2 = (euc4ToEuc2Prod z₂).2 := by
        have := congrArg (flipEuc2 fb) (congrArg Prod.snd hp_eq); rwa [flipEuc2_involutive, flipEuc2_involutive] at this
      rw [← euc2ProdToEuc4_euc4ToEuc2Prod z₁, ← euc2ProdToEuc4_euc4ToEuc2Prod z₂]
      exact congrArg euc2ProdToEuc4 (Prod.ext ha_eq hb_eq)
    have hΞ_bij : ∀ z ∈ U_box_euc4, Function.Bijective (fderiv ℝ (chartAt Euc4 (Ξ z) ∘ Ξ) z) := by
      intro z hz
      have h1_open : Φ_fl (euc4ToEuc2Prod z).1 ∈ OpenD2 := (hΦfl_rect _ ⟨hz.1.le, hz.2.1.le⟩ hz.2.2.1.le).1
      have h2_cl : flipEuc2 fb (euc4ToEuc2Prod z).2 ∈ ClosedD2 := by
        rw [mem_closedBall_zero_iff, flipEuc2_norm]; exact (hz.2.2.2.trans hr_v0_lt1).le
      let q : StandardHandle := (⟨Φ_fl (euc4ToEuc2Prod z).1, Metric.ball_subset_closedBall h1_open⟩, ⟨flipEuc2 fb (euc4ToEuc2Prod z).2, h2_cl⟩)
      let c := chartAt Euc4 (Ξ z)
      have hF_diff : DifferentiableAt ℝ (c ∘ F.extMap) (T_box z) :=
        (contMDiffAt_iff_contDiffAt.mp
          (((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
            (c.open_source.mem_nhds (mem_chart_source _ _))).comp (T_box z) F.contMDiff_extMap.contMDiffAt)).differentiableAt (by simp)
      have hc_eq : c ∘ Ξ = (c ∘ F.extMap) ∘ T_box := rfl
      rw [hc_eq, fderiv_comp z hF_diff (hT_cd.differentiable (by simp) z)]
      have hT_hfd : HasFDerivAt T_box
          ((euc4ProdCLE.symm : (Euc 2 × Euc 2) →L[ℝ] Euc4).comp
            (((fderiv ℝ Φ_fl (euc4ToEuc2Prod z).1).prodMap (flipEuc2CLE fb : Euc 2 →L[ℝ] Euc 2)).comp
              (euc4ProdCLE : Euc4 →L[ℝ] (Euc 2 × Euc 2)))) z := by
        have hd1 := (hΦfl_cd.differentiable (by simp) _).hasFDerivAt.comp (euc4ToEuc2Prod z) hasFDerivAt_fst
        have hd2 := (flipEuc2CLE fb).hasFDerivAt.comp (euc4ToEuc2Prod z) hasFDerivAt_snd
        exact euc4ProdCLE.symm.hasFDerivAt.comp z ((hd1.prodMk hd2).comp z euc4ProdCLE.hasFDerivAt)
      have hT_bij : Function.Bijective (fderiv ℝ T_box z) := by
        rw [hT_hfd.fderiv]
        exact euc4ProdCLE.symm.bijective.comp (((hΦfl_bij _).prodMap (flipEuc2CLE fb).bijective).comp euc4ProdCLE.bijective)
      exact (hF_bij q).comp hT_bij
    exact openPartialHomeomorph_of_injOn_bijective_fderiv hU_box_open hΞ_sm.contMDiffOn hΞ_inj hΞ_bij
  obtain ⟨e_box_raw, hebr_max, hebr_src, hebr_tgt, hebr_symm, hebr_left⟩ := hbuild_box false
  have h0_in_box : (0 : Euc4) ∈ U_box_euc4 := by
    refine ⟨by change -δ_arc < 0; linarith, by change (0 : ℝ) < 1 + δ_arc; linarith, by change |(0 : ℝ)| < r_t; simpa, ?_⟩
    have h02 : (euc4ToEuc2Prod (0 : Euc4)).2 = 0 := by ext i; fin_cases i <;> rfl
    rw [h02, norm_zero]; exact hr_v0_pos
  have h1_in_box : euc2ProdToEuc4 (WithLp.toLp 2 ![1, 0], 0) ∈ U_box_euc4 := by
    refine ⟨by change -δ_arc < 1; linarith, by change (1 : ℝ) < 1 + δ_arc; linarith, by change |(0 : ℝ)| < r_t; simpa, ?_⟩
    rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_zero]; exact hr_v0_pos
  -- Transversality of `w ↦ D.disc.core (y_D + w)` with `F.core ∘ Φ_fl` in `e_box_raw`:
  have hDF_tr_fl : manifoldTransverseSign4D orient (fun w : Euc 2 => discCoreMap4D D.disc (y_D + w)) (discCoreMap4D F ∘ Φ_fl) 0 0 ≠ 0 := by
    have htr1 : manifoldTransverseSign4D orient (discCoreMap4D F ∘ Φ_fl) (discCoreMap4D D.disc) 0 y_D ≠ 0 := by
      have hc := manifoldTransverseSign4D_comp_diffeo_left orient (α := discCoreMap4D F) (β := discCoreMap4D D.disc)
        (h := Φ_fl) (x := 0) (y := y_D) (hΦfl_0 ▸ hF_diff_at x_start) (hΦfl_cd.differentiable (by simp) 0)
        (det_ne_zero_of_bijective_euc2 (hΦfl_bij 0))
      rw [hc, hΦfl_0, manifoldTransverseSign4D_swap orient hDF_eq]
      intro h0; apply hDF_transv
      rcases mul_eq_zero.mp h0 with h1 | h2
      · split_ifs at h1; all_goals norm_num at h1
      · exact h2
    have hshift_fd : fderiv ℝ (fun w : Euc 2 => y_D + w) 0 = ContinuousLinearMap.id ℝ (Euc 2) := by
      simpa using ((hasFDerivAt_const (𝕜 := ℝ) y_D (0 : Euc 2)).fun_add (hasFDerivAt_id (𝕜 := ℝ) (0 : Euc 2))).fderiv
    have hshift_det : LinearMap.det (fderiv ℝ (fun w : Euc 2 => y_D + w) 0).toLinearMap ≠ 0 := by rw [hshift_fd]; simp
    have htr2 := manifoldTransverseSign4D_comp_diffeo_left orient (α := discCoreMap4D D.disc) (β := discCoreMap4D F ∘ Φ_fl)
      (h := fun w => y_D + w) (x := 0) (y := 0) (by simpa using hD_diff_at y_D)
      ((differentiableAt_const y_D).fun_add differentiableAt_id) hshift_det
    change manifoldTransverseSign4D orient (discCoreMap4D D.disc ∘ fun w => y_D + w) (discCoreMap4D F ∘ Φ_fl) 0 0 ≠ 0
    rw [htr2, add_zero, manifoldTransverseSign4D_swap orient (by change discCoreMap4D F (Φ_fl 0) = discCoreMap4D D.disc y_D; rw [hΦfl_0]; exact hDF_eq.symm)]
    intro h0; apply htr1
    rcases mul_eq_zero.mp h0 with h1 | h2
    · split_ifs at h1; all_goals norm_num at h1
    · exact h2
  have hD0_mem_ebr : discCoreMap4D D.disc (y_D + 0) ∈ e_box_raw.source := by
    rw [add_zero, hDF_eq, hebr_src]; refine ⟨0, h0_in_box, ?_⟩
    have h0p : euc4ToEuc2Prod (0 : Euc4) = (0, 0) := by apply Prod.ext <;> (ext i; fin_cases i <;> rfl)
    dsimp only [discCoreMap4D]; rw [h0p, hΦfl_0]; rfl
  have hF_horiz_ebr_all : ∀ a : Euc 2, -δ_arc < a 0 → a 0 < 1 + δ_arc → |a 1| < r_t →
      ∀ᶠ u in 𝓝 a, e_box_raw (discCoreMap4D F (Φ_fl u)) = euc2ProdToEuc4 (u, 0) := fun a ha0 ha1 ha2 => by
    have hO : IsOpen {u : Euc 2 | -δ_arc < u 0 ∧ u 0 < 1 + δ_arc ∧ |u 1| < r_t} :=
      (isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous).inter
        ((isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous continuous_const).inter
        (isOpen_lt ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.abs) continuous_const))
    filter_upwards [hO.mem_nhds ⟨ha0, ha1, ha2⟩] with u hu
    have hmem : euc2ProdToEuc4 (u, 0) ∈ U_box_euc4 :=
      ⟨hu.1, hu.2.1, hu.2.2, by rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_zero]; exact hr_v0_pos⟩
    simpa [discCoreMap4D, euc4ToEuc2Prod_euc2ProdToEuc4, flipEuc2] using hebr_left (euc2ProdToEuc4 (u, 0)) hmem
  have hF_horiz_ebr0 := hF_horiz_ebr_all 0 (by change -δ_arc < 0; linarith) (by change (0 : ℝ) < 1 + δ_arc; linarith) (by change |(0 : ℝ)| < r_t; simpa)
  have hF_horiz_ebr1 := hF_horiz_ebr_all (WithLp.toLp 2 ![1, 0]) (by change -δ_arc < 1; linarith) (by change (1 : ℝ) < 1 + δ_arc; linarith) (by change |(0 : ℝ)| < r_t; simpa)
  have hD0_ebr_cd : ContDiffAt ℝ ∞ (e_box_raw ∘ fun w : Euc 2 => discCoreMap4D D.disc (y_D + w)) 0 :=
    contMDiffAt_iff_contDiffAt.mp <|
      ((contMDiffOn_of_mem_maximalAtlas hebr_max).contMDiffAt (e_box_raw.open_source.mem_nhds hD0_mem_ebr)).comp 0
        (hD_core_sm.comp (contDiff_const.add contDiff_id).contMDiff).contMDiffAt
  have hL0_bij : Function.Bijective (fderiv ℝ (fun w : Euc 2 => (euc4ToEuc2Prod (e_box_raw (discCoreMap4D D.disc (y_D + w)))).2) 0) :=
    transverse_chart_normal_fderiv_bijective orient e_box_raw hebr_max
      (by rw [add_zero, hΦfl_0]; exact hDF_eq) hD0_mem_ebr hF_horiz_ebr0 hD0_ebr_cd
      (hD_core_sm.continuous.comp (continuous_const.add continuous_id)).continuousAt
      (hF_core_sm.continuous.comp hΦfl_cd.continuous).continuousAt hDF_tr_fl
  obtain ⟨flip_F, a₀, b₀, c₀, d₀, hdet₀, hL0_mat⟩ := exists_flip_pos_det_2d_left _ hL0_bij
  -- Flipped pipe chart `Ξ₀_fl` & `e_box`:
  let Ξ₀_fl : Euc4 → M := fun z => F.extMap (euc2ProdToEuc4 (Φ_fl (euc4ToEuc2Prod z).1, flipEuc2 flip_F (euc4ToEuc2Prod z).2))
  obtain ⟨e_box, heb_max, heb_src, heb_tgt, heb_symm, heb_left⟩ := hbuild_box flip_F
  have heb_eq_raw : ∀ m ∈ e_box_raw.source,
      e_box m = euc2ProdToEuc4 ((euc4ToEuc2Prod (e_box_raw m)).1, flipEuc2 flip_F (euc4ToEuc2Prod (e_box_raw m)).2) := by
    intro m hm; rw [hebr_src] at hm; rcases hm with ⟨z, hz, rfl⟩; rw [hebr_left z hz]
    set z' := euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, flipEuc2 flip_F (euc4ToEuc2Prod z).2)
    have hz'_in : z' ∈ U_box_euc4 := ⟨hz.1, hz.2.1, hz.2.2.1, by dsimp only [z']; rw [euc4ToEuc2Prod_euc2ProdToEuc4, flipEuc2_norm]; exact hz.2.2.2⟩
    have hΞ_eq : F.extMap (euc2ProdToEuc4 (Φ_fl (euc4ToEuc2Prod z).1, flipEuc2 false (euc4ToEuc2Prod z).2)) = Ξ₀_fl z' := by
      dsimp only [Ξ₀_fl, z']; rw [euc4ToEuc2Prod_euc2ProdToEuc4, flipEuc2_involutive]; rfl
    change e_box (F.extMap (euc2ProdToEuc4 (Φ_fl (euc4ToEuc2Prod z).1, flipEuc2 false (euc4ToEuc2Prod z).2))) = z'
    rw [hΞ_eq]; exact heb_left z' hz'_in
  -- Define `α₀`:
  let α₀ : Euc 2 → Euc 2 × Euc 2 := fun w => euc4ToEuc2Prod (e_box (discCoreMap4D D.disc (y_D + w)))
  have hα₀_0 : α₀ 0 = (0, 0) := by
    dsimp only [α₀]; rw [add_zero, hDF_eq]
    have h0eq : discCoreMap4D F x_start = Ξ₀_fl 0 := by
      dsimp only [Ξ₀_fl, discCoreMap4D]
      have h0p : euc4ToEuc2Prod (0 : Euc4) = (0, 0) := by apply Prod.ext <;> (ext i; fin_cases i <;> rfl)
      rw [h0p, hΦfl_0, flipEuc2_zero]
    rw [h0eq, heb_left 0 h0_in_box]; apply Prod.ext <;> (ext i; fin_cases i <;> rfl)
  have hDα₀ : ∀ v : Euc 2, fderiv ℝ (fun w => (α₀ w).2) 0 v = WithLp.toLp 2 ![a₀ * v 0 + b₀ * v 1, c₀ * v 0 + d₀ * v 1] := by
    have hev : (fun w => (α₀ w).2) =ᶠ[𝓝 0] (flipEuc2CLE flip_F : Euc 2 → Euc 2) ∘
        (fun w => (euc4ToEuc2Prod (e_box_raw (discCoreMap4D D.disc (y_D + w)))).2) := by
      have hcont : ContinuousAt (fun w : Euc 2 => discCoreMap4D D.disc (y_D + w)) 0 :=
        (hD_core_sm.continuous.comp (continuous_const.add continuous_id)).continuousAt
      filter_upwards [hcont.eventually (e_box_raw.open_source.mem_nhds hD0_mem_ebr)] with w hw
      change (euc4ToEuc2Prod (e_box (discCoreMap4D D.disc (y_D + w)))).2 =
        flipEuc2 flip_F (euc4ToEuc2Prod (e_box_raw (discCoreMap4D D.disc (y_D + w)))).2
      rw [heb_eq_raw _ hw, euc4ToEuc2Prod_euc2ProdToEuc4]
    have hdiff : DifferentiableAt ℝ (fun w : Euc 2 => (euc4ToEuc2Prod (e_box_raw (discCoreMap4D D.disc (y_D + w)))).2) 0 :=
      ((contDiff_snd.comp euc4ProdCLE.contDiff).contDiffAt.comp 0 hD0_ebr_cd).differentiableAt (by simp)
    rw [hev.fderiv_eq, fderiv_comp 0 (flipEuc2CLE flip_F).differentiableAt hdiff, (flipEuc2CLE flip_F).hasFDerivAt.fderiv]
    intro v; exact hL0_mat v
  -- At `s = 1` (on `D_merid`): pick `flip_b` so `α₁` has `det(D_q (α₁ q).2 |_0) > 0`!
  have hMF_tr_fl : manifoldTransverseSign4D orient (discCoreMap4D D_merid.disc) (discCoreMap4D F ∘ Φ_fl) 0 (WithLp.toLp 2 ![1, 0]) ≠ 0 := by
    have hEq1 : (discCoreMap4D F ∘ Φ_fl) (WithLp.toLp 2 ![1, 0]) = discCoreMap4D D_merid.disc 0 := by
      dsimp only [Function.comp_apply]; rw [hΦfl_1]; exact hMF_eq.symm
    rw [manifoldTransverseSign4D_swap orient hEq1]
    have hc := manifoldTransverseSign4D_comp_diffeo_left orient (α := discCoreMap4D F) (β := discCoreMap4D D_merid.disc)
      (h := Φ_fl) (x := WithLp.toLp 2 ![1, 0]) (y := 0) (hΦfl_1 ▸ hF_diff_at x_end) (hΦfl_cd.differentiable (by simp) _)
      (det_ne_zero_of_bijective_euc2 (hΦfl_bij _))
    rw [hc, hΦfl_1]
    intro h0; apply hMF_transv
    rcases mul_eq_zero.mp h0 with h1 | h2
    · split_ifs at h1; all_goals norm_num at h1
    · exact h2
  have hM0_mem_eb : discCoreMap4D D_merid.disc 0 ∈ e_box.source := by
    rw [hMF_eq, heb_src]; refine ⟨euc2ProdToEuc4 (WithLp.toLp 2 ![1, 0], 0), h1_in_box, ?_⟩
    dsimp only [Ξ₀_fl, discCoreMap4D]; rw [euc4ToEuc2Prod_euc2ProdToEuc4, hΦfl_1, flipEuc2_zero]
  have hM0_mem_ebr : discCoreMap4D D_merid.disc 0 ∈ e_box_raw.source := by
    rw [hMF_eq, hebr_src]; refine ⟨euc2ProdToEuc4 (WithLp.toLp 2 ![1, 0], 0), h1_in_box, ?_⟩
    dsimp only [discCoreMap4D]; rw [euc4ToEuc2Prod_euc2ProdToEuc4, hΦfl_1, flipEuc2_zero]
  have hF_horiz_eb1 : ∀ᶠ a in 𝓝 (WithLp.toLp 2 ![(1 : ℝ), 0] : Euc 2),
      e_box (discCoreMap4D F (Φ_fl a)) = euc2ProdToEuc4 (a, 0) := by
    have hO : IsOpen {a : Euc 2 | -δ_arc < a 0 ∧ a 0 < 1 + δ_arc ∧ |a 1| < r_t} :=
      (isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous).inter
        ((isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous continuous_const).inter
        (isOpen_lt ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.abs) continuous_const))
    filter_upwards [hO.mem_nhds ⟨by change -δ_arc < 1; linarith, by change (1 : ℝ) < 1 + δ_arc; linarith, by change |(0 : ℝ)| < r_t; simpa⟩] with a ha
    have hmem : euc2ProdToEuc4 (a, 0) ∈ U_box_euc4 :=
      ⟨ha.1, ha.2.1, ha.2.2, by rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_zero]; exact hr_v0_pos⟩
    simpa [Ξ₀_fl, discCoreMap4D, euc4ToEuc2Prod_euc2ProdToEuc4, flipEuc2_zero] using heb_left (euc2ProdToEuc4 (a, 0)) hmem
  have hM0_eb_cd : ContDiffAt ℝ ∞ (e_box ∘ discCoreMap4D D_merid.disc) 0 :=
    contMDiffAt_iff_contDiffAt.mp <|
      ((contMDiffOn_of_mem_maximalAtlas heb_max).contMDiffAt (e_box.open_source.mem_nhds hM0_mem_eb)).comp 0 hM_core_sm.contMDiffAt
  have hM0_ebr_cd : ContDiffAt ℝ ∞ (e_box_raw ∘ discCoreMap4D D_merid.disc) 0 :=
    contMDiffAt_iff_contDiffAt.mp <|
      ((contMDiffOn_of_mem_maximalAtlas hebr_max).contMDiffAt (e_box_raw.open_source.mem_nhds hM0_mem_ebr)).comp 0 hM_core_sm.contMDiffAt
  have hL1_bij : Function.Bijective (fderiv ℝ (fun q : Euc 2 => (euc4ToEuc2Prod (e_box (discCoreMap4D D_merid.disc q))).2) 0) :=
    transverse_chart_normal_fderiv_bijective orient e_box heb_max
      (by dsimp only [Function.comp_apply]; rw [hΦfl_1]; exact hMF_eq) hM0_mem_eb hF_horiz_eb1 hM0_eb_cd
      hM_core_sm.continuous.continuousAt (hF_core_sm.continuous.comp hΦfl_cd.continuous).continuousAt hMF_tr_fl
  obtain ⟨flip_b, a₁, b₁, c₁, d₁, hdet₁, hL1_mat⟩ := exists_flip_pos_det_2d _ hL1_bij
  -- Prove the EXACT orientation-sign identity for `flip_b`:
  have hflip_b_sign : (if flip_b then (-1 : ℤ) else 1) =
      manifoldTransverseSign4D orient (discCoreMap4D F) (discCoreMap4D D.disc) x_start y_D *
        manifoldTransverseSign4D orient (discCoreMap4D F) (discCoreMap4D D_merid.disc) x_end 0 := by
    set L0_raw := fderiv ℝ (fun w : Euc 2 => (euc4ToEuc2Prod (e_box_raw (discCoreMap4D D.disc (y_D + w)))).2) 0
    set L1_raw := fderiv ℝ (fun q : Euc 2 => (euc4ToEuc2Prod (e_box_raw (discCoreMap4D D_merid.disc q))).2) 0
    have hL1_eb_eq : fderiv ℝ (fun q : Euc 2 => (euc4ToEuc2Prod (e_box (discCoreMap4D D_merid.disc q))).2) 0 =
        (flipEuc2CLE flip_F : Euc 2 →L[ℝ] Euc 2).comp L1_raw := by
      have hev : (fun q => (euc4ToEuc2Prod (e_box (discCoreMap4D D_merid.disc q))).2) =ᶠ[𝓝 0]
          (flipEuc2CLE flip_F : Euc 2 → Euc 2) ∘ (fun q => (euc4ToEuc2Prod (e_box_raw (discCoreMap4D D_merid.disc q))).2) := by
        filter_upwards [hM_core_sm.continuous.continuousAt.eventually (e_box_raw.open_source.mem_nhds hM0_mem_ebr)] with q hq
        change (euc4ToEuc2Prod (e_box (discCoreMap4D D_merid.disc q))).2 =
          flipEuc2 flip_F (euc4ToEuc2Prod (e_box_raw (discCoreMap4D D_merid.disc q))).2
        rw [heb_eq_raw _ hq, euc4ToEuc2Prod_euc2ProdToEuc4]
      have hdiff : DifferentiableAt ℝ (fun q : Euc 2 => (euc4ToEuc2Prod (e_box_raw (discCoreMap4D D_merid.disc q))).2) 0 :=
        ((contDiff_snd.comp euc4ProdCLE.contDiff).contDiffAt.comp 0 hM0_ebr_cd).differentiableAt (by simp)
      rw [hev.fderiv_eq, fderiv_comp 0 (flipEuc2CLE flip_F).differentiableAt hdiff, (flipEuc2CLE flip_F).hasFDerivAt.fderiv]
    have hdet_mat : ∀ (L : Euc 2 →L[ℝ] Euc 2) (a b c d : ℝ),
        (∀ v, L v = WithLp.toLp 2 ![a * v 0 + b * v 1, c * v 0 + d * v 1]) →
        LinearMap.det L.toLinearMap = a * d - b * c := fun L a b c d hL => by
      rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis, Matrix.det_fin_two]
      have he0 : ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis 0 : Euc 2) = WithLp.toLp 2 ![(1 : ℝ), 0] := by ext i; fin_cases i <;> simp
      have he1 : ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis 1 : Euc 2) = WithLp.toLp 2 ![(0 : ℝ), 1] := by ext i; fin_cases i <;> simp
      simp only [LinearMap.toMatrix_apply, ContinuousLinearMap.coe_coe, he0, he1, hL,
        OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr,
        Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, mul_zero, add_zero, zero_add]
    have hdet_fl : ∀ fb : Bool, LinearMap.det (flipEuc2CLE fb : Euc 2 →L[ℝ] Euc 2).toLinearMap = if fb then -1 else 1 := fun fb => by
      rw [hdet_mat _ 1 0 0 (if fb then -1 else 1) (fun v => by cases fb <;> (ext i; fin_cases i <;> simp [flipEuc2CLE, flipEuc2]))]
      ring
    have hpos0 : 0 < (if flip_F then (-1 : ℝ) else 1) * LinearMap.det L0_raw.toLinearMap := by
      have h1 := hdet_mat ((flipEuc2CLE flip_F : Euc 2 →L[ℝ] Euc 2).comp L0_raw) a₀ b₀ c₀ d₀ hL0_mat
      have hcomp0 : ((flipEuc2CLE flip_F : Euc 2 →L[ℝ] Euc 2).comp L0_raw).toLinearMap =
          (flipEuc2CLE flip_F : Euc 2 →L[ℝ] Euc 2).toLinearMap.comp L0_raw.toLinearMap := rfl
      rw [hcomp0, LinearMap.det_comp, hdet_fl] at h1; linarith
    have hpos1 : 0 < (if flip_F then (-1 : ℝ) else 1) * LinearMap.det L1_raw.toLinearMap * (if flip_b then (-1 : ℝ) else 1) := by
      have h1 := hdet_mat (((flipEuc2CLE flip_F : Euc 2 →L[ℝ] Euc 2).comp L1_raw).comp (flipEuc2CLE flip_b : Euc 2 →L[ℝ] Euc 2)) a₁ b₁ c₁ d₁
        (fun v => by rw [← hL1_eb_eq]; exact hL1_mat v)
      have hcomp1 : (((flipEuc2CLE flip_F : Euc 2 →L[ℝ] Euc 2).comp L1_raw).comp (flipEuc2CLE flip_b : Euc 2 →L[ℝ] Euc 2)).toLinearMap =
          ((flipEuc2CLE flip_F : Euc 2 →L[ℝ] Euc 2).toLinearMap.comp L1_raw.toLinearMap).comp (flipEuc2CLE flip_b : Euc 2 →L[ℝ] Euc 2).toLinearMap := rfl
      rw [hcomp1, LinearMap.det_comp, LinearMap.det_comp, hdet_fl, hdet_fl] at h1
      linarith
    have hdet0_ne : LinearMap.det L0_raw.toLinearMap ≠ 0 := by intro h; rw [h, mul_zero] at hpos0; exact lt_irrefl 0 hpos0
    have hdet1_ne : LinearMap.det L1_raw.toLinearMap ≠ 0 := by intro h; rw [h, mul_zero, zero_mul] at hpos1; exact lt_irrefl 0 hpos1
    -- Chart sign is constant on `e_box_raw.source` (convex image):
    have hebr_conn : IsPreconnected e_box_raw.source := by
      rw [hebr_src]
      have hcont : Continuous (fun z : Euc4 => F.extMap (euc2ProdToEuc4 (Φ_fl (euc4ToEuc2Prod z).1, flipEuc2 false (euc4ToEuc2Prod z).2))) :=
        F.contMDiff_extMap.continuous.comp (euc4ProdCLE.symm.continuous.comp
          ((hΦfl_cd.continuous.comp euc4FstCLM.continuous).prodMk ((flipEuc2_contDiff false).continuous.comp euc4SndCLM.continuous)))
      exact hU_box_conv.isPreconnected.image _ hcont.continuousOn
    have hcs_eq : orient.chartSign e_box_raw (discCoreMap4D F x_start) =
        orient.chartSign e_box_raw (discCoreMap4D F x_end) :=
      extSphere_chartSign_const_of_isPreconnected orient hebr_max hebr_conn subset_rfl
        (by rw [← hDF_eq]; simpa using hD0_mem_ebr) (by rw [← hMF_eq]; exact hM0_mem_ebr)
    have hcs_pm := orient.chartSign_eq_pm_one e_box_raw hebr_max (discCoreMap4D F x_start)
      (by rw [← hDF_eq]; simpa using hD0_mem_ebr)
    -- `det(fderiv ℝ Φ_fl 0)` and `det(fderiv ℝ Φ_fl !₂[1, 0])` have the same sign:
    have hΦfl_same_sign : (0 < LinearMap.det (fderiv ℝ Φ_fl 0).toLinearMap ↔
        0 < LinearMap.det (fderiv ℝ Φ_fl (WithLp.toLp 2 ![1, 0])).toLinearMap) := by
      let g : ℝ → ℝ := fun t => LinearMap.det (fderiv ℝ Φ_fl (t • WithLp.toLp 2 ![1, 0])).toLinearMap
      have hg_cont : Continuous g := by
        have hfd_cont : Continuous (fun t : ℝ => fderiv ℝ Φ_fl (t • WithLp.toLp 2 ![1, 0])) :=
          (hΦfl_cd.continuous_fderiv (by simp)).comp (continuous_id.smul continuous_const)
        have hdet_eq : g = fun t =>
            (fderiv ℝ Φ_fl (t • WithLp.toLp 2 ![1, 0]) (WithLp.toLp 2 ![1, 0]) 0) *
            (fderiv ℝ Φ_fl (t • WithLp.toLp 2 ![1, 0]) (WithLp.toLp 2 ![0, 1]) 1) -
            (fderiv ℝ Φ_fl (t • WithLp.toLp 2 ![1, 0]) (WithLp.toLp 2 ![0, 1]) 0) *
            (fderiv ℝ Φ_fl (t • WithLp.toLp 2 ![1, 0]) (WithLp.toLp 2 ![1, 0]) 1) := by
          funext t; dsimp only [g]
          rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis, Matrix.det_fin_two]
          have he0 : ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis 0 : Euc 2) = WithLp.toLp 2 ![(1 : ℝ), 0] := by ext i; fin_cases i <;> simp
          have he1 : ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis 1 : Euc 2) = WithLp.toLp 2 ![(0 : ℝ), 1] := by ext i; fin_cases i <;> simp
          simp only [LinearMap.toMatrix_apply, ContinuousLinearMap.coe_coe, he0, he1,
            OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr]
        rw [hdet_eq]
        have hev : ∀ (v : Euc 2) (i : Fin 2), Continuous (fun t : ℝ => (fderiv ℝ Φ_fl (t • WithLp.toLp 2 ![1, 0]) v) i) := fun v i =>
          (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp
            ((ContinuousLinearMap.apply ℝ (Euc 2) v).continuous.comp hfd_cont)
        exact ((hev _ 0).mul (hev _ 1)).sub ((hev _ 0).mul (hev _ 1))
      have hg_ne : ∀ t : ℝ, g t ≠ 0 := fun t => det_ne_zero_of_bijective_euc2 (hΦfl_bij _)
      have hg0 : g 0 = LinearMap.det (fderiv ℝ Φ_fl 0).toLinearMap := by simp [g]
      have hg1 : g 1 = LinearMap.det (fderiv ℝ Φ_fl (WithLp.toLp 2 ![1, 0])).toLinearMap := by simp [g]
      rw [← hg0, ← hg1]
      constructor
      · intro h0; by_contra h1
        have h1' : g 1 < 0 := lt_of_le_of_ne (not_lt.mp h1) (hg_ne 1)
        obtain ⟨t, _, ht⟩ := intermediate_value_Icc' zero_le_one hg_cont.continuousOn ⟨h1'.le, h0.le⟩
        exact hg_ne t ht
      · intro h1; by_contra h0
        have h0' : g 0 < 0 := lt_of_le_of_ne (not_lt.mp h0) (hg_ne 0)
        obtain ⟨t, _, ht⟩ := intermediate_value_Icc zero_le_one hg_cont.continuousOn ⟨h0'.le, h1.le⟩
        exact hg_ne t ht
    -- Compute both transverse signs via `manifoldTransverseSign4D_horiz_eq_det_snd`:
    have hs0_chart := manifoldTransverseSign4D_horiz_eq_det_snd orient hebr_max
      (hF_core_sm.comp hΦfl_cd.contMDiff).contMDiffAt
      (hD_core_sm.comp (contDiff_const.add contDiff_id).contMDiff).contMDiffAt
      (show (discCoreMap4D F ∘ Φ_fl) 0 = discCoreMap4D D.disc (y_D + 0) by dsimp only [Function.comp_apply]; rw [hΦfl_0, add_zero]; exact hDF_eq.symm)
      (by dsimp only [Function.comp_apply]; rw [hΦfl_0, ← hDF_eq]; simpa using hD0_mem_ebr)
      hF_horiz_ebr0
    have hs1_chart := manifoldTransverseSign4D_horiz_eq_det_snd orient hebr_max
      (hF_core_sm.comp hΦfl_cd.contMDiff).contMDiffAt
      hM_core_sm.contMDiffAt
      (show (discCoreMap4D F ∘ Φ_fl) (WithLp.toLp 2 ![1, 0]) = discCoreMap4D D_merid.disc 0 by dsimp only [Function.comp_apply]; rw [hΦfl_1]; exact hMF_eq.symm)
      (by dsimp only [Function.comp_apply]; rw [hΦfl_1, ← hMF_eq]; exact hM0_mem_ebr)
      hF_horiz_ebr1
    have hs0_lhs : manifoldTransverseSign4D orient (discCoreMap4D F ∘ Φ_fl) (fun w => discCoreMap4D D.disc (y_D + w)) 0 0 =
        (if 0 < LinearMap.det (fderiv ℝ Φ_fl 0).toLinearMap then 1 else -1) *
          manifoldTransverseSign4D orient (discCoreMap4D F) (discCoreMap4D D.disc) x_start y_D := by
      have hshift_fd : fderiv ℝ (fun w : Euc 2 => y_D + w) 0 = ContinuousLinearMap.id ℝ (Euc 2) := by
        simpa using ((hasFDerivAt_const (𝕜 := ℝ) y_D (0 : Euc 2)).fun_add (hasFDerivAt_id (𝕜 := ℝ) (0 : Euc 2))).fderiv
      have hshift_det : LinearMap.det (fderiv ℝ (fun w : Euc 2 => y_D + w) 0).toLinearMap = 1 := by rw [hshift_fd]; simp
      have h1 := manifoldTransverseSign4D_comp_diffeo_left orient (α := discCoreMap4D D.disc) (β := discCoreMap4D F ∘ Φ_fl)
        (h := fun w => y_D + w) (x := 0) (y := 0) (by simpa using hD_diff_at y_D)
        ((differentiableAt_const y_D).fun_add differentiableAt_id) (by rw [hshift_det]; norm_num)
      have h2 := manifoldTransverseSign4D_comp_diffeo_left orient (α := discCoreMap4D F) (β := discCoreMap4D D.disc)
        (h := Φ_fl) (x := 0) (y := y_D) (hΦfl_0 ▸ hF_diff_at x_start) (hΦfl_cd.differentiable (by simp) 0)
        (det_ne_zero_of_bijective_euc2 (hΦfl_bij 0))
      rw [manifoldTransverseSign4D_swap orient
        (α := fun w => discCoreMap4D D.disc (y_D + w)) (β := discCoreMap4D F ∘ Φ_fl) (x := 0) (y := 0)
        (by dsimp only [Function.comp_apply]; rw [hΦfl_0, add_zero]; exact hDF_eq)]
      change manifoldTransverseSign4D orient (discCoreMap4D D.disc ∘ fun w => y_D + w) (discCoreMap4D F ∘ Φ_fl) 0 0 = _
      rw [h1, hshift_det, add_zero, ite_eq_left zero_lt_one, one_mul,
        manifoldTransverseSign4D_swap orient
          (α := discCoreMap4D F ∘ Φ_fl) (β := discCoreMap4D D.disc) (x := 0) (y := y_D)
          (by dsimp only [Function.comp_apply]; rw [hΦfl_0]; exact hDF_eq.symm),
        h2, hΦfl_0]
    have hs1_lhs : manifoldTransverseSign4D orient (discCoreMap4D F ∘ Φ_fl) (discCoreMap4D D_merid.disc) (WithLp.toLp 2 ![1, 0]) 0 =
        (if 0 < LinearMap.det (fderiv ℝ Φ_fl (WithLp.toLp 2 ![1, 0])).toLinearMap then 1 else -1) *
          manifoldTransverseSign4D orient (discCoreMap4D F) (discCoreMap4D D_merid.disc) x_end 0 := by
      have h2 := manifoldTransverseSign4D_comp_diffeo_left orient (α := discCoreMap4D F) (β := discCoreMap4D D_merid.disc)
        (h := Φ_fl) (x := WithLp.toLp 2 ![1, 0]) (y := 0) (hΦfl_1 ▸ hF_diff_at x_end) (hΦfl_cd.differentiable (by simp) _)
        (det_ne_zero_of_bijective_euc2 (hΦfl_bij _))
      rw [h2, hΦfl_1]
    change manifoldTransverseSign4D orient (discCoreMap4D F ∘ Φ_fl) (fun w => discCoreMap4D D.disc (y_D + w)) 0 0 = _ at hs0_chart
    rw [hs0_lhs] at hs0_chart
    rw [hs1_lhs] at hs1_chart
    have hΦ0_val : (discCoreMap4D F ∘ Φ_fl) 0 = discCoreMap4D F x_start := by dsimp only [Function.comp_apply]; rw [hΦfl_0]
    have hΦ1_val : (discCoreMap4D F ∘ Φ_fl) (WithLp.toLp 2 ![1, 0]) = discCoreMap4D F x_end := by dsimp only [Function.comp_apply]; rw [hΦfl_1]
    rw [hΦ0_val] at hs0_chart; rw [hΦ1_val, ← hcs_eq] at hs1_chart
    have hd0_sgn : (if 0 < LinearMap.det L0_raw.toLinearMap then (1 : ℤ) else
        if LinearMap.det L0_raw.toLinearMap < 0 then -1 else 0) = if flip_F then -1 else 1 := by
      cases flip_F <;> simp only [ite_true, ite_false, Bool.false_eq_true, one_mul, neg_one_mul] at hpos0 ⊢ <;>
        split_ifs <;> linarith
    have hd1_sgn : (if 0 < LinearMap.det L1_raw.toLinearMap then (1 : ℤ) else
        if LinearMap.det L1_raw.toLinearMap < 0 then -1 else 0) =
        (if flip_F then -1 else 1) * (if flip_b then -1 else 1) := by
      cases flip_F <;> cases flip_b <;>
        simp only [ite_true, ite_false, Bool.false_eq_true, one_mul, mul_one, neg_one_mul, mul_neg_one] at hpos1 ⊢ <;>
        split_ifs <;> linarith
    dsimp only [Function.comp_apply, id_eq] at hs0_chart hs1_chart
    change _ = orient.chartSign e_box_raw (discCoreMap4D F x_start) *
      (if 0 < LinearMap.det L0_raw.toLinearMap then 1 else if LinearMap.det L0_raw.toLinearMap < 0 then -1 else 0) at hs0_chart
    change _ = orient.chartSign e_box_raw (discCoreMap4D F x_start) *
      (if 0 < LinearMap.det L1_raw.toLinearMap then 1 else if LinearMap.det L1_raw.toLinearMap < 0 then -1 else 0) at hs1_chart
    rw [hd0_sgn] at hs0_chart; rw [hd1_sgn] at hs1_chart
    have hsf_eq : (if 0 < LinearMap.det (fderiv ℝ Φ_fl (WithLp.toLp 2 ![1, 0])).toLinearMap then (1 : ℤ) else -1) =
        (if 0 < LinearMap.det (fderiv ℝ Φ_fl 0).toLinearMap then (1 : ℤ) else -1) := by
      by_cases hφ : 0 < LinearMap.det (fderiv ℝ Φ_fl 0).toLinearMap
      · simp [hφ, hΦfl_same_sign.mp hφ]
      · simp [hφ, mt hΦfl_same_sign.mpr hφ]
    rw [hsf_eq] at hs1_chart
    have hprod := congrArg₂ (· * ·) hs0_chart hs1_chart
    cases flip_F <;> cases flip_b <;> rcases hcs_pm with hcs | hcs <;>
      by_cases hφ : 0 < LinearMap.det (fderiv ℝ Φ_fl 0).toLinearMap <;>
      simp only [hcs, hφ, ite_true, ite_false, Bool.false_eq_true, one_mul, mul_one, neg_one_mul, mul_neg_one] at hprod ⊢ <;>
      linarith
  -- Step 5: Define `M_fl := D_merid.flipU flip_b`, `C_fl := D_contr.flipU flip_b`, build `α₁`, and straighten!
  let M_fl : SmoothCap4D (b_merid.flipU flip_b) := D_merid.flipU flip_b
  let C_fl : SmoothCap4D (b_merid.flipU flip_b) := D_contr.flipU flip_b
  have hMfl_core : ∀ q : Euc 2, discCoreMap4D M_fl.disc q = discCoreMap4D D_merid.disc (flipEuc2 flip_b q) :=
    fun q => D_merid.flipU_core_eq flip_b q
  let α₁ : Euc 2 → Euc 2 × Euc 2 := fun q => euc4ToEuc2Prod (e_box (discCoreMap4D M_fl.disc q))
  have hα₁_0 : α₁ 0 = (WithLp.toLp 2 ![1, 0], 0) := by
    dsimp only [α₁]; rw [hMfl_core, flipEuc2_zero, hMF_eq]
    have h1eq : discCoreMap4D F x_end = Ξ₀_fl (euc2ProdToEuc4 (WithLp.toLp 2 ![1, 0], 0)) := by
      dsimp only [Ξ₀_fl, discCoreMap4D]; rw [euc4ToEuc2Prod_euc2ProdToEuc4, hΦfl_1, flipEuc2_zero]
    rw [h1eq, heb_left _ h1_in_box, euc4ToEuc2Prod_euc2ProdToEuc4]
  have hDα₁ : ∀ v : Euc 2, fderiv ℝ (fun q => (α₁ q).2) 0 v = WithLp.toLp 2 ![a₁ * v 0 + b₁ * v 1, c₁ * v 0 + d₁ * v 1] := by
    have hdiff : DifferentiableAt ℝ (fun q : Euc 2 => (euc4ToEuc2Prod (e_box (discCoreMap4D D_merid.disc q))).2) 0 :=
      ((contDiff_snd.comp euc4ProdCLE.contDiff).contDiffAt.comp 0 hM0_eb_cd).differentiableAt (by simp)
    have hcomp : (fun q => (α₁ q).2) = (fun q => (euc4ToEuc2Prod (e_box (discCoreMap4D D_merid.disc q))).2) ∘ (flipEuc2CLE flip_b : Euc 2 → Euc 2) := by
      funext q; dsimp only [α₁, Function.comp_apply, flipEuc2CLE]; rw [hMfl_core]; rfl
    rw [hcomp, fderiv_comp 0 (by simpa [flipEuc2CLE, flipEuc2_zero] using hdiff) (flipEuc2CLE flip_b).differentiableAt,
      (flipEuc2CLE flip_b).hasFDerivAt.fderiv]
    intro v; simpa [flipEuc2CLE, flipEuc2_zero] using hL1_mat v
  have hα₀_open : IsOpen ((fun w : Euc 2 => discCoreMap4D D.disc (y_D + w)) ⁻¹' e_box.source) :=
    e_box.open_source.preimage (hD_core_sm.continuous.comp (continuous_const.add continuous_id))
  have hMfl_core_sm : ContMDiff (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ (discCoreMap4D M_fl.disc) :=
    M_fl.disc.contMDiff_extMap.comp (euc4ProdCLE.symm.contDiff.comp (contDiff_id.prodMk contDiff_const)).contMDiff
  have hα₁_open : IsOpen (discCoreMap4D M_fl.disc ⁻¹' e_box.source) := e_box.open_source.preimage hMfl_core_sm.continuous
  have hD0_mem_eb : discCoreMap4D D.disc (y_D + 0) ∈ e_box.source := by
    rw [add_zero, hDF_eq, heb_src]; refine ⟨0, h0_in_box, ?_⟩
    dsimp only [Ξ₀_fl, discCoreMap4D]
    have h0p : euc4ToEuc2Prod (0 : Euc4) = (0, 0) := by apply Prod.ext <;> (ext i; fin_cases i <;> rfl)
    rw [h0p, hΦfl_0, flipEuc2_zero]
  obtain ⟨r_α, hr_α_pos, hr_α_sub⟩ := Metric.mem_nhds_iff.mp <|
    (hα₀_open.inter hα₁_open).mem_nhds ⟨hD0_mem_eb, by show discCoreMap4D M_fl.disc 0 ∈ e_box.source; rw [hMfl_core, flipEuc2_zero]; exact hM0_mem_eb⟩
  have hα₀_cd : ContDiffOn ℝ ∞ α₀ (Metric.ball 0 r_α) :=
    euc4ProdCLE.contDiff.comp_contDiffOn <| contMDiffOn_iff_contDiffOn.mp <|
      (contMDiffOn_of_mem_maximalAtlas heb_max).comp
        (hD_core_sm.comp (contDiff_const.add contDiff_id).contMDiff).contMDiffOn (fun w hw => (hr_α_sub hw).1)
  have hα₁_cd : ContDiffOn ℝ ∞ α₁ (Metric.ball 0 r_α) :=
    euc4ProdCLE.contDiff.comp_contDiffOn <| contMDiffOn_iff_contDiffOn.mp <|
      (contMDiffOn_of_mem_maximalAtlas heb_max).comp hMfl_core_sm.contMDiffOn (fun q hq => (hr_α_sub hq).2)
  obtain ⟨P_b, hPb_cd, hPb_lin, hPb_zero, hPb_one, hPb_bij⟩ := extSphere_gl2PosPath_between hdet₀ hdet₁ hDα₀ hDα₁
  obtain ⟨ρ_str, c_low, C_high, S_str, hρ_str_pos, h2ρ_str_α, hc_low_pos, hc_le_C,
      hS_cd, hS_core, hS_0, hS_1, hS_in_box, hS_inj, hS_bij, hS_ann⟩ :=
    straighten_two_transverse_slices_4d hδ_arc hr_t hr_v0_pos hr_α_pos α₀ α₁ hα₀_cd hα₁_cd hα₀_0 hα₁_0
      P_b hPb_cd hPb_lin hPb_zero hPb_one hPb_bij
  let U_str : Set (Euc 2 × Euc 2) := {q | -δ_arc / 2 < q.1 0 ∧ q.1 0 < 1 + δ_arc / 2 ∧ |q.1 1| < r_t / 2 ∧ ‖q.2‖ < 2 * ρ_str}
  have hU_str_open : IsOpen U_str :=
    (isOpen_lt continuous_const ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp continuous_fst)).inter
      ((isOpen_lt ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp continuous_fst) continuous_const).inter
      ((isOpen_lt (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp continuous_fst).abs) continuous_const).inter
      (isOpen_lt (continuous_norm.comp continuous_snd) continuous_const)))
  let Ξ_str : Euc 2 × Euc 2 → M := fun q => Ξ₀_fl (euc2ProdToEuc4 (S_str q))
  have hΞ_str_sm : ContMDiffOn (𝓘(ℝ, Euc 2 × Euc 2)) (𝓘(ℝ, Euc4)) ∞ Ξ_str U_str := by
    have hΞ0_sm : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Ξ₀_fl :=
      F.contMDiff_extMap.comp (euc4ProdCLE.symm.contDiff.comp
        ((hΦfl_cd.comp (contDiff_fst.comp euc4ProdCLE.contDiff)).prodMk
          ((flipEuc2_contDiff flip_F).comp (contDiff_snd.comp euc4ProdCLE.contDiff)))).contMDiff
    exact hΞ0_sm.comp_contMDiffOn (euc4ProdCLE.symm.contDiff.comp_contDiffOn hS_cd).contMDiffOn
  have hΞ_str_core : ∀ a : Euc 2, Ξ_str (a, 0) = discCoreMap4D F (Φ_fl a) := fun a => by
    dsimp only [Ξ_str, Ξ₀_fl, discCoreMap4D]; rw [hS_core a, euc4ToEuc2Prod_euc2ProdToEuc4, flipEuc2_zero]
  have heb_symm' : ∀ z ∈ U_box_euc4, e_box.symm z = Ξ₀_fl z := heb_symm
  have hΞ_str_0 : ∀ b : Euc 2, ‖b‖ < r_α → Ξ_str (0, b) = discCoreMap4D D.disc (y_D + b) := fun b hb => by
    dsimp only [Ξ_str]; rw [hS_0 b]
    have hmem : discCoreMap4D D.disc (y_D + b) ∈ e_box.source := (hr_α_sub (mem_ball_zero_iff.mpr hb)).1
    have hmem_tgt : e_box (discCoreMap4D D.disc (y_D + b)) ∈ U_box_euc4 := heb_tgt ▸ e_box.map_source hmem
    dsimp only [α₀]; rw [euc2ProdToEuc4_euc4ToEuc2Prod, ← heb_symm' _ hmem_tgt, e_box.left_inv hmem]
  have hΞ_str_1 : ∀ b : Euc 2, ‖b‖ < r_α → Ξ_str (WithLp.toLp 2 ![1, 0], b) = discCoreMap4D M_fl.disc b := fun b hb => by
    dsimp only [Ξ_str]; rw [hS_1 b]
    have hmem : discCoreMap4D M_fl.disc b ∈ e_box.source := (hr_α_sub (mem_ball_zero_iff.mpr hb)).2
    have hmem_tgt : e_box (discCoreMap4D M_fl.disc b) ∈ U_box_euc4 := heb_tgt ▸ e_box.map_source hmem
    dsimp only [α₁]; rw [euc2ProdToEuc4_euc4ToEuc2Prod, ← heb_symm' _ hmem_tgt, e_box.left_inv hmem]
  -- Step 6: Align `D.disc` at `y_D` via `align_disc_framing_locally`
  let H_D : Euc 2 × Euc 2 → Euc 2 × Euc 2 := fun q => euc4ToEuc2Prod (e_D (Ξ_str (q.2, q.1 - y_D)))
  have hHD_open : IsOpen {q : Euc 2 × Euc 2 | (q.2, q.1 - y_D) ∈ U_str ∧ Ξ_str (q.2, q.1 - y_D) ∈ e_D.source} := by
    have hswap : Continuous (fun q : Euc 2 × Euc 2 => (q.2, q.1 - y_D)) :=
      continuous_snd.prodMk (continuous_fst.sub continuous_const)
    exact (hΞ_str_sm.continuousOn.comp hswap.continuousOn (fun _ h => h)).isOpen_inter_preimage
      (hU_str_open.preimage hswap) e_D.open_source
  have hHD_mem0 : (y_D, (0 : Euc 2)) ∈ {q : Euc 2 × Euc 2 | (q.2, q.1 - y_D) ∈ U_str ∧ Ξ_str (q.2, q.1 - y_D) ∈ e_D.source} := by
    refine ⟨⟨by change -δ_arc / 2 < 0; linarith, by change (0 : ℝ) < 1 + δ_arc / 2; linarith,
      by change |(0 : ℝ)| < r_t / 2; simpa, by rw [sub_self, norm_zero]; positivity⟩, ?_⟩
    rw [sub_self, hΞ_str_core 0, hΦfl_0, ← hDF_eq, heD_src, heD_tgt]
    exact ⟨euc2ProdToEuc4 (y_D, 0), ⟨(y_D, 0), ⟨Metric.mem_ball_self hr_D_pos, Metric.mem_ball_self hr_D_pos⟩, rfl⟩, rfl⟩
  obtain ⟨ε_HD, hε_HD_pos, hε_HD_sub⟩ := Metric.mem_nhds_iff.mp (hHD_open.mem_nhds hHD_mem0)
  set R_D : ℝ := min (min (r_D / 4) (ρ_str / 2)) (ε_HD / 4)
  have hR_D_pos : 0 < R_D := lt_min (lt_min (by positivity) (by positivity)) (by positivity)
  have hHD_ball_sub : Metric.ball y_D (2 * R_D) ×ˢ Metric.ball (0 : Euc 2) (2 * R_D) ⊆
      {q : Euc 2 × Euc 2 | (q.2, q.1 - y_D) ∈ U_str ∧ Ξ_str (q.2, q.1 - y_D) ∈ e_D.source} := fun q hq => by
    apply hε_HD_sub; rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    have h1 : dist q.1 y_D < 2 * R_D := Metric.mem_ball.mp hq.1
    have h2 : dist q.2 0 < 2 * R_D := Metric.mem_ball.mp hq.2
    have hR_ε : R_D ≤ ε_HD / 4 := min_le_right _ _
    exact ⟨by linarith, by linarith⟩
  have hHD_cd : ContDiffOn ℝ ∞ H_D (Metric.ball y_D (2 * R_D) ×ˢ Metric.ball (0 : Euc 2) (2 * R_D)) := by
    have hswap_cd : ContDiff ℝ ∞ (fun q : Euc 2 × Euc 2 => (q.2, q.1 - y_D)) :=
      contDiff_snd.prodMk (contDiff_fst.sub contDiff_const)
    exact euc4ProdCLE.contDiff.comp_contDiffOn <| contMDiffOn_iff_contDiffOn.mp <|
      (contMDiffOn_of_mem_maximalAtlas heD_max).comp
        (hΞ_str_sm.comp hswap_cd.contMDiff.contMDiffOn (fun q hq => (hHD_ball_sub hq).1))
        (fun q hq => (hHD_ball_sub hq).2)
  have hHD_core : ∀ x ∈ Metric.ball y_D (2 * R_D), H_D (x, 0) = (x, 0) := fun x hx => by
    have h1 : ‖x - y_D‖ < 2 * R_D := by rwa [Metric.mem_ball, dist_eq_norm] at hx
    have hlt_α : ‖x - y_D‖ < r_α := by
      have hRD_le : R_D ≤ ρ_str / 2 := (min_le_left _ _).trans (min_le_right _ _)
      linarith only [h1, hRD_le, h2ρ_str_α, hρ_str_pos]
    have hlt_rD : ‖x - y_D‖ < r_D := by
      have hRD_le : R_D ≤ r_D / 4 := (min_le_left _ _).trans (min_le_left _ _)
      linarith only [h1, hRD_le, hr_D_pos]
    dsimp only [H_D]; rw [hΞ_str_0 (x - y_D) hlt_α, add_sub_cancel]
    dsimp only [discCoreMap4D]
    rw [(heD_inv x 0 hlt_rD (by rw [norm_zero]; exact hr_D_pos)).2, euc4ToEuc2Prod_euc2ProdToEuc4]
  have hHD_lin : ∀ v : Euc 2, fderiv ℝ (fun w : Euc 2 => (H_D (y_D, w)).2) 0 v =
      WithLp.toLp 2 ![a_D * v 0 + b_D * v 1, c_D * v 0 + d_D * v 1] := by
    have hEq_fn : (fun w : Euc 2 => (H_D (y_D, w)).2) =
        (fun w : Euc 2 => (euc4ToEuc2Prod (e_D (discCoreMap4D F (Φ_arc w)))).2) ∘ (flipEuc2CLE flip_t : Euc 2 → Euc 2) := by
      funext w; dsimp only [H_D, Function.comp_apply, flipEuc2CLE]; rw [sub_self, hΞ_str_core w]; rfl
    have hdiff : DifferentiableAt ℝ (fun w : Euc 2 => (euc4ToEuc2Prod (e_D (discCoreMap4D F (Φ_arc w)))).2) 0 :=
      ((contDiff_snd.comp euc4ProdCLE.contDiff).contDiffAt.comp 0 hFa_eD_cd).differentiableAt (by simp)
    rw [hEq_fn, fderiv_comp 0 (by simpa [flipEuc2CLE, flipEuc2_zero] using hdiff) (flipEuc2CLE flip_t).differentiableAt,
      (flipEuc2CLE flip_t).hasFDerivAt.fderiv]
    intro v; simpa [flipEuc2CLE, flipEuc2_zero] using hLD_mat v
  have hRD_open : Metric.ball y_D R_D ⊆ OpenD2 :=
    (Metric.ball_subset_ball (by have := min_le_left (r_D / 4) (ρ_str / 2); have := min_le_left (min (r_D / 4) (ρ_str / 2)) (ε_HD / 4); linarith)).trans h2rD_open
  obtain ⟨ρ_D, σ_D, hρD_pos, hρD_lt, hσD_pos, hσD_le1, hσD_rw, halign_D⟩ :=
    align_disc_framing_locally_openBase D.disc D.bij_fderiv y_D hR_D_pos hR_D_pos hRD_open H_D hHD_cd hHD_core hdet_D hHD_lin
  -- Step 7: Build local chart `e_M` of `M_fl.disc` at `0`, pick `flip_g` / `ε_g`, and align `M_fl.disc` via `align_disc_framing_locally`!
  obtain ⟨r_M, e_M, hr_M_pos, _hr_M_half, h2rM_open, heM_max, heM_tgt, heM_src, heM_inv⟩ :=
    disc_local_core_chart_4d M_fl.disc M_fl.bij_fderiv (Metric.mem_ball_self zero_lt_one)
  have hMF_tr_fl_b : manifoldTransverseSign4D orient (fun v : Euc 2 => discCoreMap4D F (Φ_fl (WithLp.toLp 2 ![1, 0] + v))) (discCoreMap4D M_fl.disc) 0 0 ≠ 0 := by
    have h1 : manifoldTransverseSign4D orient (discCoreMap4D M_fl.disc) (discCoreMap4D F ∘ Φ_fl) 0 (WithLp.toLp 2 ![1, 0]) ≠ 0 := by
      have hcm : discCoreMap4D M_fl.disc = discCoreMap4D D_merid.disc ∘ (flipEuc2CLE flip_b : Euc 2 → Euc 2) := by
        funext q; exact hMfl_core q
      rw [hcm, manifoldTransverseSign4D_comp_diffeo_left orient
        (by simpa [flipEuc2CLE, flipEuc2_zero] using hM_diff_at 0)
        (flipEuc2CLE flip_b).differentiableAt
        (by rw [(flipEuc2CLE flip_b).hasFDerivAt.fderiv]; exact det_ne_zero_of_bijective_euc2 (flipEuc2CLE flip_b).bijective)]
      intro h0; apply hMF_tr_fl
      rcases mul_eq_zero.mp h0 with h1' | h2'
      · split_ifs at h1'; all_goals norm_num at h1'
      · simpa [flipEuc2CLE, flipEuc2_zero] using h2'
    have hEq1 : discCoreMap4D M_fl.disc 0 = (discCoreMap4D F ∘ Φ_fl) (WithLp.toLp 2 ![1, 0]) := by
      rw [hMfl_core, flipEuc2_zero]; dsimp only [Function.comp_apply]; rw [hΦfl_1]; exact hMF_eq
    have h2 : manifoldTransverseSign4D orient (discCoreMap4D F ∘ Φ_fl) (discCoreMap4D M_fl.disc) (WithLp.toLp 2 ![1, 0]) 0 ≠ 0 := by
      rw [manifoldTransverseSign4D_swap orient hEq1]; exact h1
    have hFfl_diff : DifferentiableAt ℝ (chartAt Euc4 ((discCoreMap4D F ∘ Φ_fl) (WithLp.toLp 2 ![1, 0])) ∘ (discCoreMap4D F ∘ Φ_fl)) (WithLp.toLp 2 ![1, 0]) := by
      let c := chartAt Euc4 ((discCoreMap4D F ∘ Φ_fl) (WithLp.toLp 2 ![1, 0]))
      exact (contMDiffAt_iff_contDiffAt.mp
        (((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
          (c.open_source.mem_nhds (mem_chart_source _ _))).comp _ (hF_core_sm.comp hΦfl_cd.contMDiff).contMDiffAt)).differentiableAt (by simp)
    have hsh_fd : fderiv ℝ (fun v : Euc 2 => (WithLp.toLp 2 ![(1 : ℝ), 0] : Euc 2) + v) 0 = ContinuousLinearMap.id ℝ (Euc 2) := by
      simpa using ((hasFDerivAt_const (𝕜 := ℝ) (WithLp.toLp 2 ![(1 : ℝ), 0] : Euc 2) (0 : Euc 2)).fun_add (hasFDerivAt_id (𝕜 := ℝ) (0 : Euc 2))).fderiv
    have hsh_det : LinearMap.det (fderiv ℝ (fun v : Euc 2 => (WithLp.toLp 2 ![(1 : ℝ), 0] : Euc 2) + v) 0).toLinearMap ≠ 0 := by rw [hsh_fd]; simp
    have hsh_diff : DifferentiableAt ℝ (fun v : Euc 2 => (WithLp.toLp 2 ![(1 : ℝ), 0] : Euc 2) + v) 0 :=
      (differentiableAt_const _).fun_add differentiableAt_id
    have htr_sh := manifoldTransverseSign4D_comp_diffeo_left orient (α := discCoreMap4D F ∘ Φ_fl) (β := discCoreMap4D M_fl.disc)
      (h := fun v => (WithLp.toLp 2 ![(1 : ℝ), 0] : Euc 2) + v) (x := 0) (y := 0) (by simpa using hFfl_diff) hsh_diff hsh_det
    change manifoldTransverseSign4D orient ((discCoreMap4D F ∘ Φ_fl) ∘ fun v => (WithLp.toLp 2 ![(1 : ℝ), 0] : Euc 2) + v) (discCoreMap4D M_fl.disc) 0 0 ≠ 0
    rw [htr_sh]
    intro h0; apply h2
    rcases mul_eq_zero.mp h0 with h1' | h2'
    · split_ifs at h1'; all_goals norm_num at h1'
    · simpa using h2'
  have hF1_mem_eM : discCoreMap4D F (Φ_fl (WithLp.toLp 2 ![1, 0] + 0)) ∈ e_M.source := by
    rw [add_zero, hΦfl_1, ← hMF_eq, ← flipEuc2_zero flip_b, ← hMfl_core, heM_src, heM_tgt]
    exact ⟨euc2ProdToEuc4 (0, 0), ⟨(0, 0), ⟨Metric.mem_ball_self hr_M_pos, Metric.mem_ball_self hr_M_pos⟩, rfl⟩, rfl⟩
  have hM_horiz_eM : ∀ᶠ q in 𝓝 (0 : Euc 2), e_M (discCoreMap4D M_fl.disc q) = euc2ProdToEuc4 (q, 0) := by
    filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr_M_pos)] with q hq
    exact (heM_inv q 0 (by simpa [Metric.mem_ball, dist_eq_norm] using hq) (by simpa using hr_M_pos)).2
  have hF1_eM_cd : ContDiffAt ℝ ∞ (e_M ∘ fun v : Euc 2 => discCoreMap4D F (Φ_fl (WithLp.toLp 2 ![1, 0] + v))) 0 :=
    contMDiffAt_iff_contDiffAt.mp <|
      ((contMDiffOn_of_mem_maximalAtlas heM_max).contMDiffAt (e_M.open_source.mem_nhds hF1_mem_eM)).comp 0
        ((hF_core_sm.comp hΦfl_cd.contMDiff).comp (contDiff_const.add contDiff_id).contMDiff).contMDiffAt
  have hLM_bij : Function.Bijective (fderiv ℝ (fun v : Euc 2 => (euc4ToEuc2Prod (e_M (discCoreMap4D F (Φ_fl (WithLp.toLp 2 ![1, 0] + v))))).2) 0) :=
    transverse_chart_normal_fderiv_bijective orient e_M heM_max
      (by rw [add_zero, hΦfl_1, hMfl_core, flipEuc2_zero]; exact hMF_eq.symm)
      hF1_mem_eM hM_horiz_eM hF1_eM_cd
      ((hF_core_sm.continuous.comp hΦfl_cd.continuous).comp (continuous_const.add continuous_id)).continuousAt
      hMfl_core_sm.continuous.continuousAt hMF_tr_fl_b
  obtain ⟨flip_g, a_g, b_g, c_g, d_g, hdet_g, hLg_mat⟩ := exists_flip_pos_det_2d _ hLM_bij
  let ε_g : ℝ := if flip_g then -1 else 1
  have hε_g : ε_g = 1 ∨ ε_g = -1 := by cases flip_g <;> simp [ε_g]
  have h1_plus_fl : ∀ v : Euc 2, WithLp.toLp 2 ![1 + v 0, ε_g * v 1] = WithLp.toLp 2 ![1, 0] + flipEuc2 flip_g v := fun v => by
    cases flip_g <;> (ext i; fin_cases i <;> simp [ε_g, flipEuc2])
  let f_g : Euc 2 × Euc 2 → Euc 2 × Euc 2 := fun p => (WithLp.toLp 2 ![1 + p.2 0, ε_g * p.2 1], p.1)
  have hfg_cd : ContDiff ℝ ∞ f_g := by
    have heq : f_g = fun p => (WithLp.toLp 2 ![1, 0] + flipEuc2 flip_g p.2, p.1) := by funext p; dsimp only [f_g]; rw [h1_plus_fl]
    rw [heq]; exact (contDiff_const.add ((flipEuc2_contDiff flip_g).comp contDiff_snd)).prodMk contDiff_fst
  let H_M : Euc 2 × Euc 2 → Euc 2 × Euc 2 := fun p => euc4ToEuc2Prod (e_M (Ξ_str (f_g p)))
  have hHM_open : IsOpen {p : Euc 2 × Euc 2 | f_g p ∈ U_str ∧ Ξ_str (f_g p) ∈ e_M.source} :=
    (hΞ_str_sm.continuousOn.comp hfg_cd.continuous.continuousOn (fun _ h => h)).isOpen_inter_preimage
      (hU_str_open.preimage hfg_cd.continuous) e_M.open_source
  have hHM_mem0 : ((0 : Euc 2), (0 : Euc 2)) ∈ {p : Euc 2 × Euc 2 | f_g p ∈ U_str ∧ Ξ_str (f_g p) ∈ e_M.source} := by
    have h10 : f_g (0, 0) = (WithLp.toLp 2 ![1, 0], 0) := Prod.ext (by ext i; fin_cases i <;> simp [f_g]) rfl
    show f_g (0, 0) ∈ U_str ∧ Ξ_str (f_g (0, 0)) ∈ e_M.source
    rw [h10]
    refine ⟨⟨by change -δ_arc / 2 < 1; linarith only [hδ_arc], by change (1 : ℝ) < 1 + δ_arc / 2; linarith only [hδ_arc],
      by change |(0 : ℝ)| < r_t / 2; simpa using hr_t, by rw [norm_zero]; positivity⟩, ?_⟩
    rw [hΞ_str_core]; simpa [add_zero] using hF1_mem_eM
  obtain ⟨ε_HM, hε_HM_pos, hε_HM_sub⟩ := Metric.mem_nhds_iff.mp (hHM_open.mem_nhds hHM_mem0)
  set R_M : ℝ := min (min (r_M / 4) (ρ_str / 2)) (min (1 / 2) (ε_HM / 4))
  have hR_M_pos : 0 < R_M := lt_min (lt_min (by positivity) (by positivity)) (lt_min (by norm_num) (by positivity))
  have hR_M_le_half : R_M ≤ 1 / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hHM_ball_sub : Metric.ball (0 : Euc 2) (2 * R_M) ×ˢ Metric.ball (0 : Euc 2) (2 * R_M) ⊆
      {p : Euc 2 × Euc 2 | f_g p ∈ U_str ∧ Ξ_str (f_g p) ∈ e_M.source} := fun p hp => by
    apply hε_HM_sub; rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    have h1 : dist p.1 0 < 2 * R_M := Metric.mem_ball.mp hp.1
    have h2 : dist p.2 0 < 2 * R_M := Metric.mem_ball.mp hp.2
    have hR_ε : R_M ≤ ε_HM / 4 := (min_le_right _ _).trans (min_le_right _ _)
    exact ⟨by linarith only [h1, hR_ε, hε_HM_pos], by linarith only [h2, hR_ε, hε_HM_pos]⟩
  have hHM_cd : ContDiffOn ℝ ∞ H_M (Metric.ball (0 : Euc 2) (2 * R_M) ×ˢ Metric.ball (0 : Euc 2) (2 * R_M)) :=
    euc4ProdCLE.contDiff.comp_contDiffOn <| contMDiffOn_iff_contDiffOn.mp <|
      (contMDiffOn_of_mem_maximalAtlas heM_max).comp
        (hΞ_str_sm.comp hfg_cd.contMDiff.contMDiffOn (fun p hp => (hHM_ball_sub hp).1))
        (fun p hp => (hHM_ball_sub hp).2)
  have hHM_core : ∀ q ∈ Metric.ball (0 : Euc 2) (2 * R_M), H_M (q, 0) = (q, 0) := fun q hq => by
    have h1 : ‖q‖ < 2 * R_M := mem_ball_zero_iff.mp hq
    have hRM_str : R_M ≤ ρ_str / 2 := (min_le_left _ _).trans (min_le_right _ _)
    have hRM_rM : R_M ≤ r_M / 4 := (min_le_left _ _).trans (min_le_left _ _)
    have hlt_α : ‖q‖ < r_α := by linarith only [h1, hRM_str, h2ρ_str_α, hρ_str_pos]
    have hlt_rM : ‖q‖ < r_M := by linarith only [h1, hRM_rM, hr_M_pos]
    dsimp only [H_M, f_g]
    have h10 : (WithLp.toLp 2 ![1 + (0 : Euc 2) 0, ε_g * (0 : Euc 2) 1] : Euc 2) = WithLp.toLp 2 ![1, 0] := by
      ext i; fin_cases i <;> simp
    rw [h10, hΞ_str_1 q hlt_α]
    dsimp only [discCoreMap4D]
    rw [(heM_inv q 0 (by simpa using hlt_rM) (by rw [norm_zero]; exact hr_M_pos)).2, euc4ToEuc2Prod_euc2ProdToEuc4]
  have hHM_lin : ∀ v : Euc 2, fderiv ℝ (fun w : Euc 2 => (H_M (0, w)).2) 0 v =
      WithLp.toLp 2 ![a_g * v 0 + b_g * v 1, c_g * v 0 + d_g * v 1] := by
    have hEq_fn : (fun w : Euc 2 => (H_M (0, w)).2) =
        (fun v : Euc 2 => (euc4ToEuc2Prod (e_M (discCoreMap4D F (Φ_fl (WithLp.toLp 2 ![1, 0] + v))))).2) ∘
          (flipEuc2CLE flip_g : Euc 2 → Euc 2) := by
      funext w
      change (euc4ToEuc2Prod (e_M (Ξ_str (WithLp.toLp 2 ![1 + w 0, ε_g * w 1], 0)))).2 =
        (euc4ToEuc2Prod (e_M (discCoreMap4D F (Φ_fl (WithLp.toLp 2 ![1, 0] + flipEuc2 flip_g w))))).2
      rw [h1_plus_fl, hΞ_str_core]
    have hdiff : DifferentiableAt ℝ (fun v : Euc 2 => (euc4ToEuc2Prod (e_M (discCoreMap4D F (Φ_fl (WithLp.toLp 2 ![1, 0] + v))))).2) 0 :=
      ((contDiff_snd.comp euc4ProdCLE.contDiff).contDiffAt.comp 0 hF1_eM_cd).differentiableAt (by simp)
    rw [hEq_fn, fderiv_comp 0 (by simpa [flipEuc2CLE, flipEuc2_zero] using hdiff) (flipEuc2CLE flip_g).differentiableAt,
      (flipEuc2CLE flip_g).hasFDerivAt.fderiv]
    intro v; simpa [flipEuc2CLE, flipEuc2_zero] using hLg_mat v
  have hRM_open : Metric.ball (0 : Euc 2) R_M ⊆ OpenD2 :=
    Metric.ball_subset_ball (by linarith only [hR_M_le_half])
  obtain ⟨ρ_M, σ_M, hρM_pos, hρM_lt, hσM_pos, hσM_le1, hσM_rw, halign_M⟩ :=
    align_disc_framing_locally_openBase M_fl.disc M_fl.bij_fderiv 0 hR_M_pos hR_M_pos hRM_open H_M hHM_cd hHM_core hdet_g hHM_lin
  -- Step 8: Compactness separation radii for `C_avoid`, `F`, `D`, `D_contr`, `D_merid` collar/far, and `V_s0`!
  obtain ⟨r_sep_C, hr_sep_C_pos, hr_sep_C_disj⟩ :=
    disc_extMap_disjoint_compact_of_core_disjoint F hK_arc_cpt hC_cpt (hC_disj.mono_left (Set.image_mono hK_arc_sub))
  have hBdy_cpt : IsCompact (Set.range b_merid.map) := by
    have : CompactSpace BoundaryS1 := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
    have : CompactSpace attachingRegion := isCompact_iff_compactSpace.mp
      ((isCompact_sphere (0 : Euc2) 1).isClosed.preimage (continuous_subtype_val.comp continuous_fst)).isCompact
    exact isCompact_range b_merid.isEmbedding.continuous
  obtain ⟨V_s0, r_sep_V, hVs0_open, hVs0_sub, hBdy_Vs0, hr_sep_V_pos, hVs0_disj_C, hr_sep_V_disj⟩ :=
    extSphere_open_nbhd_disjoint_compact_tube F hBdy_cpt hVseam_open hVseam_bdy hC_cpt hBdy_avoid_C hK_arc_cpt
      (hBdy_avoid_arc.mono_right (Set.image_mono hK_arc_sub))
  let U_outer_open : Set (Euc 2) :=
    Φ_fl_inv ⁻¹' {u : Euc 2 | -δ_s_raw < u 0 ∧ u 0 < 1 + δ_s_raw ∧ |u 1| < r_t_raw}
  have hU_outer_open : IsOpen U_outer_open :=
    ((isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous).inter
      ((isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous continuous_const).inter
      (isOpen_lt ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.abs) continuous_const))).preimage
      ((flipEuc2_contDiff flip_t).continuous.comp hΦainv_cd.continuous)
  have hK_arc_sub_Uouter : K_arc ⊆ U_outer_open := by
    rintro _ ⟨u, hu, rfl⟩
    show -δ_s_raw < (Φ_fl_inv (Φ_fl u)) 0 ∧ (Φ_fl_inv (Φ_fl u)) 0 < 1 + δ_s_raw ∧ |(Φ_fl_inv (Φ_fl u)) 1| < r_t_raw
    rw [hΦfl_linv]
    exact ⟨by linarith only [hu.1.1, hδ_half, hδ_s_raw], by linarith only [hu.1.2, hδ_half, hδ_s_raw], by linarith only [hu.2, hr_half, hr_t_raw]⟩
  have hUouter_sub_Kouter : U_outer_open ⊆ K_outer := fun x hx =>
    ⟨Φ_fl_inv x, ⟨⟨hx.1.le, hx.2.1.le⟩, hx.2.2.le⟩, by dsimp only [Φ_fl, Φ_fl_inv, Function.comp_apply]; rw [flipEuc2_involutive, hΦa_rinv]⟩
  let S_F_far : Set M := F.core '' {x : ClosedD2 | x.1 ∉ U_outer_open}
  have hSF_cpt : IsCompact S_F_far :=
    ((isCompact_univ : IsCompact (Set.univ : Set ClosedD2)).of_isClosed_subset
      (hU_outer_open.isClosed_compl.preimage continuous_subtype_val) (Set.subset_univ _)).image F.core.continuous
  have hSF_disj : Disjoint (discCoreMap4D F '' K_arc) S_F_far := by
    rw [Set.disjoint_left]; rintro _ ⟨x₁, hx₁, rfl⟩ ⟨x₂, hx₂, hEq⟩
    exact hx₂ ((hF_no_self x₁ (hK_arc_sub hx₁) x₂ hEq).symm ▸ hK_arc_sub_Uouter hx₁)
  obtain ⟨r_sep_F, hr_sep_F_pos, hr_sep_F_disj⟩ :=
    disc_extMap_disjoint_compact_of_core_disjoint F hK_arc_cpt hSF_cpt hSF_disj
  let S_D_far : Set M := D.disc.core '' {x : ClosedD2 | 2 * ρ_str ≤ ‖(x : Euc 2) - y_D‖}
  have hSD_cpt : IsCompact S_D_far :=
    ((isCompact_univ : IsCompact (Set.univ : Set ClosedD2)).of_isClosed_subset
      (isClosed_le continuous_const ((continuous_subtype_val.sub continuous_const).norm)) (Set.subset_univ _)).image D.disc.core.continuous
  have hSD_disj : Disjoint (discCoreMap4D F '' K_arc) S_D_far := by
    rw [Set.disjoint_left]; rintro _ ⟨x₁, hx₁, rfl⟩ ⟨x₂, hx₂, hEq⟩
    have hy := hD_avoid_arc x₂ ⟨x₁, hK_arc_sub hx₁, hEq.symm⟩
    have h0 : ‖(x₂ : Euc 2) - y_D‖ = 0 := by rw [hy, sub_self, norm_zero]
    have hx2_ge : 2 * ρ_str ≤ ‖(x₂ : Euc 2) - y_D‖ := hx₂
    linarith only [hx2_ge, h0, hρ_str_pos]
  obtain ⟨r_sep_D, hr_sep_D_pos, hr_sep_D_disj⟩ :=
    disc_extMap_disjoint_compact_of_core_disjoint F hK_arc_cpt hSD_cpt hSD_disj
  -- Disjointness from `D_contr` core, `D_merid` collar `{2/3 ≤ ‖p.1‖}`, and `M_fl` far core `{2 * ρ_str ≤ ‖q‖}`:
  let S_M_far : Set M := M_fl.disc.core '' {q : ClosedD2 | 2 * ρ_str ≤ ‖(q : Euc 2)‖}
  have hSM_cpt : IsCompact S_M_far :=
    ((isCompact_univ : IsCompact (Set.univ : Set ClosedD2)).of_isClosed_subset
      (isClosed_le continuous_const continuous_subtype_val.norm) (Set.subset_univ _)).image M_fl.disc.core.continuous
  have hSM_disj : Disjoint (discCoreMap4D F '' K_arc) S_M_far := by
    rw [Set.disjoint_left]; rintro _ ⟨x₁, hx₁, rfl⟩ ⟨q, hq, hEq⟩
    let q' : ClosedD2 := ⟨flipEuc2 flip_b q.1, by rw [mem_closedBall_zero_iff, flipEuc2_norm]; exact mem_closedBall_zero_iff.mp q.2⟩
    have hEq' : D_merid.disc.core q' = discCoreMap4D F x₁ := by
      change D_merid.disc.framing (q', ⟨0, mem_closedBall_self zero_le_one⟩) = discCoreMap4D F x₁
      rw [← D_merid.disc.extMap_eq (q', ⟨0, mem_closedBall_self zero_le_one⟩)]
      change discCoreMap4D D_merid.disc (flipEuc2 flip_b q.1) = discCoreMap4D F x₁
      rw [← hMfl_core q.1]
      exact (M_fl.disc.extMap_eq (q, ⟨0, mem_closedBall_self zero_le_one⟩)).trans hEq
    have hq0 : flipEuc2 flip_b q.1 = 0 := hM_only q' ⟨x₁, hK_arc_sub hx₁, hEq'.symm⟩
    have hqn : ‖(q : Euc 2)‖ = 0 := by rw [← flipEuc2_norm flip_b q.1, hq0, norm_zero]
    have hq_ge : 2 * ρ_str ≤ ‖(q : Euc 2)‖ := hq
    linarith only [hq_ge, hqn, hρ_str_pos]
  let S_M_col : Set M := D_merid.disc.framing '' {p : StandardHandle | 2 / 3 ≤ ‖(p.1 : Euc2)‖}
  have hSMcol_cpt : IsCompact S_M_col :=
    ((isCompact_univ : IsCompact (Set.univ : Set StandardHandle)).of_isClosed_subset
      (isClosed_le continuous_const (continuous_norm.comp (continuous_subtype_val.comp continuous_fst)))
      (Set.subset_univ _)).image D_merid.disc.framing.continuous
  have hSC_core_cpt : IsCompact (Set.range D_contr.disc.core) := isCompact_range D_contr.disc.core.continuous
  have hZ3far_cpt : IsCompact (S_M_far ∪ S_M_col ∪ Set.range D_contr.disc.core) :=
    (hSM_cpt.union hSMcol_cpt).union hSC_core_cpt
  have hZ3far_disj : Disjoint (discCoreMap4D F '' K_arc) (S_M_far ∪ S_M_col ∪ Set.range D_contr.disc.core) :=
    (hSM_disj.union_right (hM_col_avoid_arc.symm.mono_left (Set.image_mono hK_arc_sub))).union_right
      (hC_avoid_arc.symm.mono_left (Set.image_mono hK_arc_sub))
  obtain ⟨r_sep_Z3, hr_sep_Z3_pos, hr_sep_Z3_disj⟩ :=
    disc_extMap_disjoint_compact_of_core_disjoint F hK_arc_cpt hZ3far_cpt hZ3far_disj
  -- Step 9: Choose `ρ₀`, `η`, align BOTH `D.disc` (`η`) and `M_fl.disc` (`2 * η`), glue `(M_al, C_fl)` via `exists_punctured_merid_contr_cap_ST`, and tube via `bounded_smooth_tube_disc_into_cap`!
  obtain ⟨η_tube, hηt_pos, hηt_8, hηt_bij⟩ := exists_eta_modelFramedTube4D_bijective
  have hC_pos : 0 < C_high := lt_of_lt_of_le hc_low_pos hc_le_C
  set r_sep_all : ℝ := min (min r_tube_max r_v0_raw) (min (min r_sep_C r_sep_V) (min r_sep_F (min r_sep_D r_sep_Z3)))
  have hr_sep_all_pos : 0 < r_sep_all :=
    lt_min (lt_min hr_tube_max hr_v0_raw_pos) (lt_min (lt_min hr_sep_C_pos hr_sep_V_pos) (lt_min hr_sep_F_pos (lt_min hr_sep_D_pos hr_sep_Z3_pos)))
  set ρ₀ : ℝ := min (min ρ_D ρ_M) (min (min (min (1 / 4) ρ_str) ρ_cap) (min (r_sep_all / (2 * C_high)) (min (1 / (2 * C_high)) (r_D / 2))))
  have hρ₀_pos : 0 < ρ₀ := lt_min (lt_min hρD_pos hρM_pos)
    (lt_min (lt_min (lt_min (by norm_num) hρ_str_pos) hρ_cap) (lt_min (by positivity) (lt_min (by positivity) (by positivity))))
  have hρ₀_le_D : ρ₀ ≤ ρ_D := (min_le_left _ _).trans (min_le_left _ _)
  have hρ₀_le_M : ρ₀ ≤ ρ_M := (min_le_left _ _).trans (min_le_right _ _)
  have hρ₀_le_qtr : ρ₀ ≤ 1 / 4 := (((min_le_right _ _).trans (min_le_left _ _)).trans (min_le_left _ _)).trans (min_le_left _ _)
  have hρ₀_le_str : ρ₀ ≤ ρ_str := (((min_le_right _ _).trans (min_le_left _ _)).trans (min_le_left _ _)).trans (min_le_right _ _)
  have hρ₀_le_cap : ρ₀ ≤ ρ_cap := ((min_le_right _ _).trans (min_le_left _ _)).trans (min_le_right _ _)
  have hρ₀_le_sep : ρ₀ ≤ r_sep_all / (2 * C_high) := ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _)
  have hρ₀_le_one : ρ₀ ≤ 1 / (2 * C_high) := (((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_left _ _)
  have hρ₀_le_rD : ρ₀ ≤ r_D / 2 := (((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_right _ _)
  set η : ℝ := min (min σ_D (σ_M / 2)) (min η_tube (min (δ_arc / 8) (r_t / 8)))
  have hη_pos : 0 < η := lt_min (lt_min hσD_pos (half_pos hσM_pos)) (lt_min hηt_pos (lt_min (by positivity) (by positivity)))
  have hη_le_σD : η ≤ σ_D := (min_le_left _ _).trans (min_le_left _ _)
  have h2η_le_σM : 2 * η ≤ σ_M := by have h : η ≤ σ_M / 2 := (min_le_left _ _).trans (min_le_right _ _); linarith
  have hη_le_t : η ≤ η_tube := (min_le_right _ _).trans (min_le_left _ _)
  have hη_8 : η ≤ 1 / 8 := hη_le_t.trans hηt_8
  have hη_s : 2 * η < δ_arc / 2 := by
    have hle : η ≤ δ_arc / 8 := ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _)
    linarith only [hle, hδ_arc]
  have hη_rt : 2 * η < r_t / 2 := by
    have hle : η ≤ r_t / 8 := ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)
    linarith only [hle, hr_t]
  obtain ⟨D_al, hDal_core, hDal_bij, hDal_out, hDal_in, hDal_rng, hDal_int⟩ := halign_D η hη_pos hη_le_σD
  obtain ⟨M_al_disc, hMal_core, hMal_bij, hMal_out, hMal_in, hMal_rng, hMal_int⟩ :=
    halign_M (2 * η) (by positivity) h2η_le_σM
  let M_al : SmoothCap4D (b_merid.flipU flip_b) :=
    { disc := M_al_disc
      bij_fderiv := hMal_bij
      open_disj_bdy := M_fl.open_disj_bdy.mono_left hMal_int }
  have hMfl_inj : Function.Injective M_fl.disc.framing := by
    intro p₁ p₂ hEq
    let q₁ : StandardHandle := (⟨flipEuc2 flip_b p₁.1.1, by rw [mem_closedBall_zero_iff, flipEuc2_norm]; exact mem_closedBall_zero_iff.mp p₁.1.2⟩, p₁.2)
    let q₂ : StandardHandle := (⟨flipEuc2 flip_b p₂.1.1, by rw [mem_closedBall_zero_iff, flipEuc2_norm]; exact mem_closedBall_zero_iff.mp p₂.1.2⟩, p₂.2)
    have hH : ∀ p : StandardHandle, M_fl.disc.framing p = D_merid.disc.framing
        (⟨flipEuc2 flip_b p.1.1, by rw [mem_closedBall_zero_iff, flipEuc2_norm]; exact mem_closedBall_zero_iff.mp p.1.2⟩, p.2) := fun p => by
      change D_merid.disc.extMap (flipU4 flip_b (handleToEuc4 p)) = _
      rw [← D_merid.disc.extMap_eq]; simp [flipU4, handleToEuc4]
    have hq := hM_inj ((hH p₁).symm.trans (hEq.trans (hH p₂)))
    apply Prod.ext
    · apply Subtype.ext
      have := congrArg (fun x : StandardHandle => flipEuc2 flip_b x.1.1) hq
      simpa [flipEuc2_involutive] using this
    · exact (Prod.mk.inj hq).2
  have hMal_eq_Mfl : ∀ p : StandardHandle, (2 / 3 ≤ ‖(p.1 : Euc2)‖ ∨ (p.2 : Euc2) = 0) →
      M_al.disc.framing p = M_fl.disc.framing p := fun p hp => by
    rcases hp with hcol | hv0
    · rw [← M_al.disc.extMap_eq p, ← M_fl.disc.extMap_eq p]
      exact hMal_out p.1.1 p.2.1 (by rw [sub_zero]; linarith only [hcol, hρM_lt, hR_M_le_half])
    · have hp0 : p = (p.1, ⟨0, mem_closedBall_self zero_le_one⟩) := Prod.ext rfl (Subtype.ext hv0)
      rw [hp0]; exact congrArg (fun f : C(ClosedD2, M) => f p.1) hMal_core
  have hMal_inj_col_core : ∀ p q : StandardHandle,
      (2 / 3 ≤ ‖(p.1 : Euc2)‖ ∨ (p.2 : Euc2) = 0) →
      (2 / 3 ≤ ‖(q.1 : Euc2)‖ ∨ (q.2 : Euc2) = 0) →
      M_al.disc.framing p = M_al.disc.framing q → p = q := fun p q hp hq hEq =>
    hMfl_inj ((hMal_eq_Mfl p hp).symm.trans (hEq.trans (hMal_eq_Mfl q hq)))
  have hCfl_disj_Mal : Disjoint (C_fl.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
      (M_al.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) := by
    have h1 : C_fl.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} =
        D_contr.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} := D_contr.flipU_open_eq flip_b
    have h2 : M_fl.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} =
        D_merid.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} := D_merid.flipU_open_eq flip_b
    exact (h1 ▸ h2 ▸ hC_disj_M).mono_right hMal_int
  have hCfl_tr : ∀ x y : ClosedD2, x ≠ y → C_fl.disc.core x = C_fl.disc.core y →
      manifoldTransverseSign4D orient (discCoreMap4D C_fl.disc) (discCoreMap4D C_fl.disc) x.1 y.1 ≠ 0 := fun x y hxy hEq => by
    let x' : ClosedD2 := ⟨flipEuc2 flip_b x.1, by rw [mem_closedBall_zero_iff, flipEuc2_norm]; exact mem_closedBall_zero_iff.mp x.2⟩
    let y' : ClosedD2 := ⟨flipEuc2 flip_b y.1, by rw [mem_closedBall_zero_iff, flipEuc2_norm]; exact mem_closedBall_zero_iff.mp y.2⟩
    have hEq' : D_contr.disc.core x' = D_contr.disc.core y' := by
      have hx := D_contr.flipU_core_eq flip_b x.1
      have hy := D_contr.flipU_core_eq flip_b y.1
      change D_contr.disc.framing (x', ⟨0, mem_closedBall_self zero_le_one⟩) =
        D_contr.disc.framing (y', ⟨0, mem_closedBall_self zero_le_one⟩)
      rw [← D_contr.disc.extMap_eq (x', ⟨0, mem_closedBall_self zero_le_one⟩),
        ← D_contr.disc.extMap_eq (y', ⟨0, mem_closedBall_self zero_le_one⟩)]
      change discCoreMap4D D_contr.disc (flipEuc2 flip_b x.1) = discCoreMap4D D_contr.disc (flipEuc2 flip_b y.1)
      rw [← hx, ← hy]
      exact (C_fl.disc.extMap_eq (x, ⟨0, mem_closedBall_self zero_le_one⟩)).trans
        (hEq.trans (C_fl.disc.extMap_eq (y, ⟨0, mem_closedBall_self zero_le_one⟩)).symm)
    have hne' : x' ≠ y' := fun h => hxy (Subtype.ext (by
      have := congrArg (fun z : ClosedD2 => flipEuc2 flip_b z.1) h; simpa [x', y', flipEuc2_involutive] using this))
    rw [D_contr.flipU_sign_eq orient flip_b (by
      have h1 : discCoreMap4D D_contr.disc (flipEuc2 flip_b x.1) = D_contr.disc.core x' :=
        D_contr.disc.extMap_eq (x', ⟨0, mem_closedBall_self zero_le_one⟩)
      have h2 : discCoreMap4D D_contr.disc (flipEuc2 flip_b y.1) = D_contr.disc.core y' :=
        D_contr.disc.extMap_eq (y', ⟨0, mem_closedBall_self zero_le_one⟩)
      exact h1.trans (hEq'.trans h2.symm))]
    exact hC_transv x' y' hne' hEq'
  have hCfl_fin : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ C_fl.disc.core p.1 = C_fl.disc.core p.2}.Finite := by
    let f : ClosedD2 × ClosedD2 → ClosedD2 × ClosedD2 := fun p =>
      (⟨flipEuc2 flip_b p.1.1, by rw [mem_closedBall_zero_iff, flipEuc2_norm]; exact mem_closedBall_zero_iff.mp p.1.2⟩,
       ⟨flipEuc2 flip_b p.2.1, by rw [mem_closedBall_zero_iff, flipEuc2_norm]; exact mem_closedBall_zero_iff.mp p.2.2⟩)
    have hf_inv : ∀ p, f (f p) = p := fun p => Prod.ext (Subtype.ext (flipEuc2_involutive flip_b p.1.1)) (Subtype.ext (flipEuc2_involutive flip_b p.2.1))
    refine (hC_fin.preimage (f := f) (fun a _ b _ h => by have := congrArg f h; rwa [hf_inv, hf_inv] at this)).subset ?_
    rintro ⟨x, y⟩ ⟨hne, hEq⟩
    refine ⟨fun h => hne (Subtype.ext (by have := congrArg (fun z : ClosedD2 => flipEuc2 flip_b z.1) h; simpa [f, flipEuc2_involutive] using this)), ?_⟩
    change D_contr.disc.framing ((f (x, y)).1, ⟨0, mem_closedBall_self zero_le_one⟩) =
      D_contr.disc.framing ((f (x, y)).2, ⟨0, mem_closedBall_self zero_le_one⟩)
    rw [← D_contr.disc.extMap_eq ((f (x, y)).1, ⟨0, mem_closedBall_self zero_le_one⟩),
      ← D_contr.disc.extMap_eq ((f (x, y)).2, ⟨0, mem_closedBall_self zero_le_one⟩)]
    change discCoreMap4D D_contr.disc (flipEuc2 flip_b x.1) = discCoreMap4D D_contr.disc (flipEuc2 flip_b y.1)
    rw [← D_contr.flipU_core_eq flip_b x.1, ← D_contr.flipU_core_eq flip_b y.1]
    exact (C_fl.disc.extMap_eq (x, ⟨0, mem_closedBall_self zero_le_one⟩)).trans
      (hEq.trans (C_fl.disc.extMap_eq (y, ⟨0, mem_closedBall_self zero_le_one⟩)).symm)
  have hCfl_nt : ∀ x y z : ClosedD2, x ≠ y → x ≠ z → y ≠ z → C_fl.disc.core x = C_fl.disc.core y → C_fl.disc.core x ≠ C_fl.disc.core z := by
    intro x y z hxy hxz hyz hEq hEq2
    let lift : ClosedD2 → ClosedD2 := fun w => ⟨flipEuc2 flip_b w.1, by rw [mem_closedBall_zero_iff, flipEuc2_norm]; exact mem_closedBall_zero_iff.mp w.2⟩
    have hcore_l : ∀ w : ClosedD2, C_fl.disc.core w = D_contr.disc.core (lift w) := fun w => by
      change C_fl.disc.framing (w, ⟨0, mem_closedBall_self zero_le_one⟩) =
        D_contr.disc.framing (lift w, ⟨0, mem_closedBall_self zero_le_one⟩)
      rw [← C_fl.disc.extMap_eq (w, ⟨0, mem_closedBall_self zero_le_one⟩),
        ← D_contr.disc.extMap_eq (lift w, ⟨0, mem_closedBall_self zero_le_one⟩)]
      exact D_contr.flipU_core_eq flip_b w.1
    have hinj : Function.Injective lift := fun a b h => Subtype.ext (by
      have := congrArg (fun w : ClosedD2 => flipEuc2 flip_b w.1) h; simpa [lift, flipEuc2_involutive] using this)
    rw [hcore_l x, hcore_l y] at hEq; rw [hcore_l x, hcore_l z] at hEq2
    exact hC_nt (lift x) (lift y) (lift z) (fun h => hxy (hinj h)) (fun h => hxz (hinj h)) (fun h => hyz (hinj h)) hEq hEq2
  have hC_ord_fin : (orderedDPSet4D (discCoreMap4D D_contr.disc)).Finite := by
    refine (hC_fin.image (fun p : ClosedD2 × ClosedD2 => ((p.1 : Euc2), (p.2 : Euc2)))).subset ?_
    rintro ⟨u, v⟩ ⟨hu, hv, huv, hEq⟩
    refine ⟨(⟨u, hu⟩, ⟨v, hv⟩), ⟨fun h => huv (congrArg Subtype.val h), ?_⟩, rfl⟩
    change D_contr.disc.framing (⟨u, hu⟩, ⟨0, mem_closedBall_self zero_le_one⟩) =
      D_contr.disc.framing (⟨v, hv⟩, ⟨0, mem_closedBall_self zero_le_one⟩)
    rw [← D_contr.disc.extMap_eq (⟨u, hu⟩, ⟨0, mem_closedBall_self zero_le_one⟩),
      ← D_contr.disc.extMap_eq (⟨v, hv⟩, ⟨0, mem_closedBall_self zero_le_one⟩)]
    exact hEq
  have hCfl_bal : discSelfInterSignSum orient C_fl.disc = 0 := by
    rw [D_contr.flipU_signSum orient flip_b hC_ord_fin, hC_bal]
  have hVs0_bdy_fl : Set.range (b_merid.flipU flip_b).map ⊆ V_s0 := by
    rw [FramedDiskBoundary.range_flipU]; exact hBdy_Vs0
  obtain ⟨δ_s, F_cap, D_cz, hδs0, hδs8, hCz_rng_fl, hCz_core_rng_fl, _hCz_col, hCz_dp, hCz_fin, hCz_nt, hCz_bal,
      hFcap_sm, hFcap_bij, hFcap_notK, hFcap_in, hFcap_out, hFcap_Vs, hFcap_col, hFcap_inj_core, hFcap_disj, hFcap_img⟩ :=
    exists_punctured_merid_contr_cap_ST orient M_al hMal_inj_col_core C_fl hCfl_disj_Mal
      hCfl_tr hCfl_fin hCfl_nt hCfl_bal hρ₀_pos hρ₀_le_qtr hε_g V_s0 hVs0_open hVs0_bdy_fl (hVseam_K.mono_left hVs0_sub)
  -- Define `Φ_pipe` and `U_pipe`, verify `hmatch_disc` and `hmatch_cap`, then invoke `bounded_smooth_tube_disc_into_cap`!
  let Φ_pipe : Euc4 → M := fun y => Ξ_str ((euc4ToEuc2Prod y).1, ρ₀ • (euc4ToEuc2Prod y).2)
  let U_pipe : Set Euc4 := {y : Euc4 | -(δ_arc / 2) < y 0 ∧ y 0 < 1 + δ_arc / 2 ∧ |y 1| < r_t / 2 ∧ ‖(euc4ToEuc2Prod y).2‖ < 3 / 2}
  have hpipe_to_str : ∀ y ∈ U_pipe, ((euc4ToEuc2Prod y).1, ρ₀ • (euc4ToEuc2Prod y).2) ∈ U_str := fun y hy => by
    refine ⟨by change -δ_arc / 2 < y 0; linarith only [hy.1], hy.2.1, hy.2.2.1, ?_⟩
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hρ₀_pos]; nlinarith only [hy.2.2.2, hρ₀_le_str, hρ₀_pos]
  have hΦ_pipe_sm : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ_pipe U_pipe :=
    hΞ_str_sm.comp ((contDiff_fst.comp euc4ProdCLE.contDiff).prodMk ((contDiff_snd.comp euc4ProdCLE.contDiff).const_smul ρ₀)).contMDiff.contMDiffOn hpipe_to_str
  have hΞ_str_inj : Set.InjOn Ξ_str U_str := by
    intro q₁ hq₁ q₂ hq₂ hEq
    have hs1 : euc2ProdToEuc4 (S_str q₁) ∈ U_box_euc4 := by
      have hb := hS_in_box q₁ hq₁; exact ⟨hb.1, hb.2.1, hb.2.2.1, by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact hb.2.2.2⟩
    have hs2 : euc2ProdToEuc4 (S_str q₂) ∈ U_box_euc4 := by
      have hb := hS_in_box q₂ hq₂; exact ⟨hb.1, hb.2.1, hb.2.2.1, by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact hb.2.2.2⟩
    have hS_eq : S_str q₁ = S_str q₂ := by
      have h1 := congrArg (fun m => euc4ToEuc2Prod (e_box m)) hEq
      change euc4ToEuc2Prod (e_box (Ξ₀_fl (euc2ProdToEuc4 (S_str q₁)))) =
        euc4ToEuc2Prod (e_box (Ξ₀_fl (euc2ProdToEuc4 (S_str q₂)))) at h1
      rw [heb_left _ hs1, heb_left _ hs2, euc4ToEuc2Prod_euc2ProdToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] at h1
      exact h1
    exact hS_inj hq₁ hq₂ hS_eq
  have hΦ_pipe_inj : Set.InjOn Φ_pipe U_pipe := fun y₁ hy₁ y₂ hy₂ hEq => by
    have hp := hΞ_str_inj (hpipe_to_str y₁ hy₁) (hpipe_to_str y₂ hy₂) hEq
    have ha := (Prod.mk.inj hp).1
    have hb := smul_right_injective (Euc 2) hρ₀_pos.ne' (Prod.mk.inj hp).2
    rw [← euc2ProdToEuc4_euc4ToEuc2Prod y₁, ← euc2ProdToEuc4_euc4ToEuc2Prod y₂]
    exact congrArg euc2ProdToEuc4 (Prod.ext ha hb)
  have hΦ_pipe_bij : ∀ y ∈ U_pipe, Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ_pipe y) ∘ Φ_pipe) y) := by
    intro y hy
    have hq := hpipe_to_str y hy
    have hb := hS_in_box _ hq
    set s := S_str ((euc4ToEuc2Prod y).1, ρ₀ • (euc4ToEuc2Prod y).2)
    have h1_open : Φ_fl s.1 ∈ OpenD2 := (hΦfl_rect s.1 ⟨hb.1.le, hb.2.1.le⟩ hb.2.2.1.le).1
    have h2_cl : flipEuc2 flip_F s.2 ∈ ClosedD2 := by
      rw [mem_closedBall_zero_iff, flipEuc2_norm]; exact (hb.2.2.2.trans hr_v0_lt1).le
    let p_sh : StandardHandle := (⟨Φ_fl s.1, Metric.ball_subset_closedBall h1_open⟩, ⟨flipEuc2 flip_F s.2, h2_cl⟩)
    let L_scale : Euc4 →L[ℝ] (Euc 2 × Euc 2) :=
      ((ContinuousLinearMap.id ℝ (Euc 2)).prodMap (ρ₀ • ContinuousLinearMap.id ℝ (Euc 2))).comp (euc4ProdCLE : Euc4 →L[ℝ] (Euc 2 × Euc 2))
    let T_fl : Euc 2 × Euc 2 → Euc4 := fun q => euc2ProdToEuc4 (Φ_fl q.1, flipEuc2 flip_F q.2)
    have hLsc_bij : Function.Bijective L_scale :=
      (Function.bijective_id.prodMap ⟨fun v₁ v₂ h => smul_right_injective (Euc 2) hρ₀_pos.ne' h,
        fun w => ⟨ρ₀⁻¹ • w, by simp only [smul_smul, mul_inv_cancel₀ hρ₀_pos.ne', one_smul]⟩⟩).comp euc4ProdCLE.bijective
    have hTfl_hfd : HasFDerivAt T_fl
        ((euc4ProdCLE.symm : (Euc 2 × Euc 2) →L[ℝ] Euc4).comp
          ((fderiv ℝ Φ_fl s.1).prodMap (flipEuc2CLE flip_F : Euc 2 →L[ℝ] Euc 2))) s := by
      have hd1 := (hΦfl_cd.differentiable (by simp) _).hasFDerivAt.comp s hasFDerivAt_fst
      have hd2 := (flipEuc2CLE flip_F).hasFDerivAt.comp s hasFDerivAt_snd
      exact euc4ProdCLE.symm.hasFDerivAt.comp s (hd1.prodMk hd2)
    let c := chartAt Euc4 (Φ_pipe y)
    have hval_s : F.extMap (T_fl s) = Φ_pipe y := by dsimp only [Φ_pipe, Ξ_str, Ξ₀_fl, T_fl, s]; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    have hF_diff : DifferentiableAt ℝ (c ∘ F.extMap) (T_fl s) :=
      (contMDiffAt_iff_contDiffAt.mp
        (((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
          (c.open_source.mem_nhds (hval_s ▸ mem_chart_source _ _))).comp (T_fl s) F.contMDiff_extMap.contMDiffAt)).differentiableAt (by simp)
    have hS_at : DifferentiableAt ℝ S_str (L_scale y) := (hS_cd.contDiffAt (hU_str_open.mem_nhds hq)).differentiableAt (by simp)
    have hcomp_eq : c ∘ Φ_pipe = (((c ∘ F.extMap) ∘ T_fl) ∘ S_str) ∘ L_scale := by
      funext z; change c (Ξ_str ((euc4ToEuc2Prod z).1, ρ₀ • (euc4ToEuc2Prod z).2)) =
        c (F.extMap (T_fl (S_str ((euc4ToEuc2Prod z).1, ρ₀ • (euc4ToEuc2Prod z).2))))
      dsimp only [Ξ_str, Ξ₀_fl, T_fl]; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    have htot := ((hF_diff.hasFDerivAt.comp s hTfl_hfd).comp (L_scale y) hS_at.hasFDerivAt).comp y L_scale.hasFDerivAt
    rw [hcomp_eq, htot.fderiv]
    have hF_bij_s : Function.Bijective (fderiv ℝ (c ∘ F.extMap) (T_fl s)) := by
      have hTs_eq : T_fl s = handleToEuc4 p_sh := rfl
      have hc_eq : c = chartAt Euc4 (F.extMap (handleToEuc4 p_sh)) := by rw [← hTs_eq, hval_s]
      rw [hTs_eq, hc_eq]; exact hF_bij p_sh
    exact hF_bij_s.comp ((euc4ProdCLE.symm.bijective.comp ((hΦfl_bij s.1).prodMap (flipEuc2CLE flip_F).bijective)).comp ((hS_bij _ hq).comp hLsc_bij))
  have hΦ_pipe_avoid : ∀ y ∈ U_pipe, Φ_pipe y ∉ K := fun y hy => by
    have hb := hS_in_box _ (hpipe_to_str y hy)
    set s := S_str ((euc4ToEuc2Prod y).1, ρ₀ • (euc4ToEuc2Prod y).2)
    have h1_cl : Φ_fl s.1 ∈ ClosedD2 := Metric.ball_subset_closedBall (hΦfl_rect s.1 ⟨hb.1.le, hb.2.1.le⟩ hb.2.2.1.le).1
    have h2_cl : flipEuc2 flip_F s.2 ∈ ClosedD2 := by rw [mem_closedBall_zero_iff, flipEuc2_norm]; exact (hb.2.2.2.trans hr_v0_lt1).le
    let p_sh : StandardHandle := (⟨Φ_fl s.1, h1_cl⟩, ⟨flipEuc2 flip_F s.2, h2_cl⟩)
    exact Set.disjoint_left.mp F.disjoint_K ⟨p_sh, (F.extMap_eq p_sh).symm.trans (by
      dsimp only [Φ_pipe, Ξ_str, Ξ₀_fl, p_sh, handleToEuc4]; rw [euc4ToEuc2Prod_euc2ProdToEuc4])⟩
  have hmatch_disc : ∀ x w : Euc 2, 15 / 16 * ρ₀ < ‖x - y_D‖ → ‖x - y_D‖ ≤ ρ₀ → ‖w‖ ^ 2 ≤ 2 →
      D_al.extMap (euc2ProdToEuc4 (x, w)) = Φ_pipe (euc2ProdToEuc4 (η • w, ρ₀⁻¹ • (x - y_D))) := fun x w _ hx hw => by
    rw [hDal_in x w (hx.trans hρ₀_le_D) hw]
    have hxw_in : (x, η • w) ∈ Metric.ball y_D (2 * R_D) ×ˢ Metric.ball (0 : Euc 2) (2 * R_D) := by
      refine ⟨by rw [Metric.mem_ball, dist_eq_norm]; linarith only [hx, hρ₀_le_D, hρD_lt, hR_D_pos], ?_⟩
      rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos hη_pos]
      have hw_lt2 : ‖w‖ < 2 := by nlinarith only [hw, norm_nonneg w]
      have h1 : η * ‖w‖ < σ_D * 2 := by nlinarith only [hη_le_σD, hw_lt2, hη_pos, norm_nonneg w]
      linarith only [h1, hσD_rw, hR_D_pos]
    have hsrc : Ξ_str (η • w, x - y_D) ∈ e_D.source := (hHD_ball_sub hxw_in).2
    have htgt : e_D (Ξ_str (η • w, x - y_D)) ∈ e_D.target := e_D.map_source hsrc
    rw [heD_tgt] at htgt; rcases htgt with ⟨⟨x', w'⟩, ⟨hx', hw'⟩, hEq⟩
    dsimp only [H_D]; rw [← hEq, euc4ToEuc2Prod_euc2ProdToEuc4]
    have hinv := (heD_inv x' w' (by rwa [Metric.mem_ball, dist_eq_norm] at hx') (mem_ball_zero_iff.mp hw')).1
    rw [← hinv, hEq, e_D.left_inv hsrc]
    dsimp only [Φ_pipe]; rw [euc4ToEuc2Prod_euc2ProdToEuc4, smul_smul, mul_inv_cancel₀ hρ₀_pos.ne', one_smul]
  have hmatch_cap : ∀ x w : Euc 2, 1 / 2 * ρ₀ ≤ ‖x - y_D‖ → ‖x - y_D‖ < 9 / 16 * ρ₀ → ‖w‖ ^ 2 ≤ 2 →
      F_cap (euc2ProdToEuc4 ((ρ₀ / 2)⁻¹ • (x - y_D), (1 / 2 : ℝ) • w)) =
        Φ_pipe (euc2ProdToEuc4 (WithLp.toLp 2 ![1 - η * w 0, η * w 1],
          ((1 / (2 * ‖ρ₀⁻¹ • (x - y_D)‖ ^ 2)) : ℝ) • (ρ₀⁻¹ • (x - y_D)))) := fun x w hx_lo hx_hi hw => by
    set u : Euc 2 := ρ₀⁻¹ • (x - y_D)
    have hu_norm : ‖u‖ = ρ₀⁻¹ * ‖x - y_D‖ := by dsimp only [u]; rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hρ₀_pos]
    have hu_lo : 1 / 2 ≤ ‖u‖ := by rw [hu_norm, inv_mul_eq_div, le_div_iff₀ hρ₀_pos]; linarith only [hx_lo]
    have hu_hi : ‖u‖ < 9 / 16 := by rw [hu_norm, inv_mul_eq_div, div_lt_iff₀ hρ₀_pos]; linarith only [hx_hi]
    have hu_pos : 0 < ‖u‖ := by linarith only [hu_lo]
    have hy_eq : (ρ₀ / 2)⁻¹ • (x - y_D) = (2 : ℝ) • u := by
      dsimp only [u]; rw [smul_smul]; congr 1; field_simp [hρ₀_pos.ne']
    have hy_norm : ‖(ρ₀ / 2)⁻¹ • (x - y_D)‖ = 2 * ‖u‖ := by
      rw [hy_eq, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hci_2u : circleInv2D ((2 : ℝ) • u) = ((1 / (2 * ‖u‖ ^ 2)) : ℝ) • u := by
      unfold circleInv2D; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2), smul_smul]
      congr 1; field_simp [hu_pos.ne']
    have hw_half_lt1 : ‖(1 / 2 : ℝ) • w‖ < 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      nlinarith only [hw, norm_nonneg w]
    rw [hFcap_out (euc2ProdToEuc4 ((ρ₀ / 2)⁻¹ • (x - y_D), (1 / 2 : ℝ) • w))
      (by rw [euc4ToEuc2Prod_euc2ProdToEuc4, hy_norm]; linarith only [hu_lo, hρ₀_le_qtr])
      (by rw [euc4ToEuc2Prod_euc2ProdToEuc4, hy_norm]; linarith only [hu_hi])
      (by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact hw_half_lt1)]
    rw [euc4ToEuc2Prod_euc2ProdToEuc4, hy_eq, hci_2u]
    set q : Euc 2 := ρ₀ • (((1 / (2 * ‖u‖ ^ 2)) : ℝ) • u)
    set w' : Euc 2 := normalTubeSignCLE ε_g hε_g ((1 / 2 : ℝ) • w)
    have hq_norm : ‖q‖ ≤ ρ₀ := by
      dsimp only [q]; rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hρ₀_pos,
        abs_of_pos (by positivity : (0 : ℝ) < 1 / (2 * ‖u‖ ^ 2))]
      have h1 : 1 / (2 * ‖u‖ ^ 2) * ‖u‖ ≤ 1 := by
        have : 1 / (2 * ‖u‖ ^ 2) * ‖u‖ = 1 / (2 * ‖u‖) := by field_simp [hu_pos.ne']
        rw [this, div_le_one (by linarith only [hu_pos])]; linarith only [hu_lo]
      nlinarith only [h1, hρ₀_pos]
    have hw'_sq : ‖w'‖ ^ 2 ≤ 2 := by
      dsimp only [w']; rw [normalTubeSignCLE_norm]; nlinarith only [hw_half_lt1, norm_nonneg ((1 / 2 : ℝ) • w)]
    change M_al_disc.extMap (euc2ProdToEuc4 (q, w')) = _
    rw [hMal_in q w' (by rw [sub_zero]; exact hq_norm.trans hρ₀_le_M) hw'_sq]
    have h2ηw' : (2 * η) • w' = η • normalTubeSignCLE ε_g hε_g w := by
      dsimp only [w']; rw [map_smul, smul_smul]; congr 1; ring
    have hqw_in : (q, (2 * η) • w') ∈ Metric.ball (0 : Euc 2) (2 * R_M) ×ˢ Metric.ball (0 : Euc 2) (2 * R_M) := by
      refine ⟨by rw [mem_ball_zero_iff]; linarith only [hq_norm, hρ₀_le_M, hρM_lt, hR_M_pos], ?_⟩
      rw [h2ηw', mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos hη_pos, normalTubeSignCLE_norm]
      have hw_lt2 : ‖w‖ < 2 := by nlinarith only [hw, norm_nonneg w]
      have h1 : η * ‖w‖ < (σ_M / 2) * 2 := by nlinarith only [h2η_le_σM, hw_lt2, hη_pos, norm_nonneg w]
      linarith only [h1, hσM_rw, hR_M_pos]
    have hsrc : Ξ_str (f_g (q, (2 * η) • w')) ∈ e_M.source := (hHM_ball_sub hqw_in).2
    have htgt : e_M (Ξ_str (f_g (q, (2 * η) • w'))) ∈ e_M.target := e_M.map_source hsrc
    rw [heM_tgt] at htgt; rcases htgt with ⟨⟨q', v'⟩, ⟨hq', hv'⟩, hEq⟩
    dsimp only [H_M]; rw [← hEq, euc4ToEuc2Prod_euc2ProdToEuc4]
    have hinv := (heM_inv q' v' (by simpa [Metric.mem_ball, dist_eq_norm] using hq') (mem_ball_zero_iff.mp hv')).1
    rw [← hinv, hEq, e_M.left_inv hsrc]
    dsimp only [Φ_pipe, f_g]; rw [euc4ToEuc2Prod_euc2ProdToEuc4, h2ηw']
    congr 1; apply Prod.ext
    · ext i; fin_cases i
      · change 1 + η * (-(w 0)) = 1 - η * w 0; ring
      · change ε_g * (η * (ε_g * w 1)) = η * w 1
        rcases hε_g with hε | hε <;> rw [hε] <;> ring
    · rfl
  have hcl_open : Metric.closedBall y_D ρ₀ ⊆ OpenD2 := fun x hx =>
    h2rD_open (by rw [Metric.mem_ball]; have hle := Metric.mem_closedBall.mp hx; linarith only [hle, hρ₀_le_rD, hr_D_pos])
  obtain ⟨D', hD'_bij, hD'_out_fr, hD'_out, hD'_tube, hD'_in, hD'_rng, hD'_int⟩ :=
    bounded_smooth_tube_disc_into_cap D_al hDal_bij F_cap hFcap_sm hFcap_bij hFcap_notK
      y_D hρ₀_pos hcl_open hη_pos hη_8 hη_s hη_rt (hηt_bij η hη_pos hη_le_t)
      Φ_pipe hΦ_pipe_sm hΦ_pipe_bij hΦ_pipe_avoid hmatch_disc hmatch_cap
  -- Step 10: Verify tube bounds `r_in`, `r_out`, global disjointness, and Zone-3 local/global core properties!
  set r_in : ℝ := (c_low / 4) * ρ₀
  set r_out : ℝ := (3 / 2) * C_high * ρ₀
  have hr_in_pos : 0 < r_in := by positivity
  have hr_in_lt : r_in < r_out := by dsimp only [r_in, r_out]; nlinarith only [hc_le_C, hc_low_pos, hρ₀_pos]
  have hr_out_lt_sep : r_out < r_sep_all := by
    have h1 : 2 * C_high * ρ₀ ≤ r_sep_all := by
      have h2 := (le_div_iff₀ (by positivity : 0 < 2 * C_high)).mp hρ₀_le_sep; linarith only [h2]
    dsimp only [r_out]; nlinarith only [h1, hC_pos, hρ₀_pos]
  have hr_out_le : r_out ≤ min 1 r_tube_max := by
    refine le_min ?_ ?_
    · have h1 : 2 * C_high * ρ₀ ≤ 1 := by
        have h2 := (le_div_iff₀ (by positivity : 0 < 2 * C_high)).mp hρ₀_le_one; linarith only [h2]
      dsimp only [r_out]; nlinarith only [h1, hC_pos, hρ₀_pos]
    · exact hr_out_lt_sep.le.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hUtube_sub : Φ_pipe '' U_pipe ⊆ F.extMap '' (euc2ProdToEuc4 '' (K_arc ×ˢ Metric.ball (0 : Euc 2) r_out)) := by
    rintro _ ⟨y, hy, rfl⟩
    have hq := hpipe_to_str y hy
    have hb := hS_in_box _ hq
    have hann := hS_ann _ hq
    refine ⟨euc2ProdToEuc4 (Φ_fl (S_str ((euc4ToEuc2Prod y).1, ρ₀ • (euc4ToEuc2Prod y).2)).1,
        flipEuc2 flip_F (S_str ((euc4ToEuc2Prod y).1, ρ₀ • (euc4ToEuc2Prod y).2)).2),
      ⟨(Φ_fl (S_str ((euc4ToEuc2Prod y).1, ρ₀ • (euc4ToEuc2Prod y).2)).1,
        flipEuc2 flip_F (S_str ((euc4ToEuc2Prod y).1, ρ₀ • (euc4ToEuc2Prod y).2)).2),
        ⟨⟨(S_str _).1, ⟨⟨hb.1.le, hb.2.1.le⟩, hb.2.2.1.le⟩, rfl⟩, ?_⟩, rfl⟩, ?_⟩
    · rw [mem_ball_zero_iff, flipEuc2_norm]
      have hn : ‖ρ₀ • (euc4ToEuc2Prod y).2‖ < (3 / 2) * ρ₀ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hρ₀_pos]; nlinarith only [hy.2.2.2, hρ₀_pos]
      dsimp only [r_out]; nlinarith only [hann.2, hn, hC_pos]
    · dsimp only [Φ_pipe, Ξ_str, Ξ₀_fl]; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
  have htube_shell : ∀ x : ClosedD2, 1 / 2 * ρ₀ ≤ ‖(x : Euc 2) - y_D‖ → ‖(x : Euc 2) - y_D‖ < ρ₀ →
      ∃ x_F ∈ K_arc, ∃ b_F : Euc 2, r_in < ‖b_F‖ ∧ ‖b_F‖ < r_out ∧
        D'.core x = F.extMap (euc2ProdToEuc4 (x_F, b_F)) := by
    intro x hx_lo hx_hi; rw [hD'_tube x hx_lo hx_hi]
    set u : Euc 2 := ρ₀⁻¹ • ((x : Euc 2) - y_D)
    have hu_norm : ‖u‖ = ρ₀⁻¹ * ‖(x : Euc 2) - y_D‖ := by dsimp only [u]; rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hρ₀_pos]
    have hu_Icc : ‖u‖ ∈ Set.Icc (1 / 2 : ℝ) 1 :=
      ⟨by rw [hu_norm, inv_mul_eq_div, le_div_iff₀ hρ₀_pos]; linarith only [hx_lo],
       by rw [hu_norm, inv_mul_eq_div, div_le_one hρ₀_pos]; linarith only [hx_hi]⟩
    have hm := modelFramedTube4D_mem_pipeBox hη_pos hη_8 hη_s hη_rt hu_Icc.1 hu_Icc.2 (by simp : ‖(0 : Euc 2)‖ ^ 2 ≤ 2)
    set y := modelFramedTube4D η (euc2ProdToEuc4 (u, 0))
    have hy : y ∈ U_pipe := ⟨hm.1, hm.2.1, hm.2.2.1, hm.2.2.2.2⟩
    have hq := hpipe_to_str y hy; have hb := hS_in_box _ hq; have hann := hS_ann _ hq
    refine ⟨Φ_fl (S_str ((euc4ToEuc2Prod y).1, ρ₀ • (euc4ToEuc2Prod y).2)).1,
      ⟨(S_str _).1, ⟨⟨hb.1.le, hb.2.1.le⟩, hb.2.2.1.le⟩, rfl⟩,
      flipEuc2 flip_F (S_str ((euc4ToEuc2Prod y).1, ρ₀ • (euc4ToEuc2Prod y).2)).2, ?_, ?_, ?_⟩
    · rw [flipEuc2_norm]
      have hn : (1 / 4) * ρ₀ < ‖ρ₀ • (euc4ToEuc2Prod y).2‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hρ₀_pos]; nlinarith only [hm.2.2.2.1, hρ₀_pos]
      dsimp only [r_in]; nlinarith only [hann.1, hn, hc_low_pos]
    · rw [flipEuc2_norm]
      have hn : ‖ρ₀ • (euc4ToEuc2Prod y).2‖ < (3 / 2) * ρ₀ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hρ₀_pos]; nlinarith only [hm.2.2.2.2, hρ₀_pos]
      dsimp only [r_out]; nlinarith only [hann.2, hn, hC_pos]
    · dsimp only [Φ_pipe, Ξ_str, Ξ₀_fl]; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
  -- Helper: norm rescaling `‖(ρ₀ / 2)⁻¹ • (x - y_D)‖ = 2 * ‖x - y_D‖ / ρ₀`:
  have hy_sc_norm : ∀ x : Euc 2, ‖(ρ₀ / 2)⁻¹ • (x - y_D)‖ = ‖x - y_D‖ / (ρ₀ / 2) := fun x => by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (half_pos hρ₀_pos), inv_mul_eq_div]
  have hFcap_img_sub : F_cap '' {y : Euc4 | ‖(euc4ToEuc2Prod y).1‖ ≤ 1 ∧ ‖(euc4ToEuc2Prod y).2‖ ≤ 3 / 4} ⊆
      Set.range D_contr.disc.framing ∪ Set.range D_merid.disc.framing ∪ V_s0 := by
    refine hFcap_img.trans ?_
    have h1 : Set.range C_fl.disc.framing = Set.range D_contr.disc.framing := D_contr.flipU_range_eq flip_b
    have h2 : Set.range M_al.disc.framing ⊆ Set.range D_merid.disc.framing := hMal_rng.trans (D_merid.flipU_range_eq flip_b).subset
    rw [h1]; exact Set.union_subset_union_left _ (Set.union_subset_union_right _ h2)
  have hMcol_al_sub : M_al.disc.framing '' {p : StandardHandle | 2 / 3 ≤ ‖(p.1 : Euc2)‖} ⊆
      D_merid.disc.framing '' {p : StandardHandle | 2 / 3 ≤ ‖(p.1 : Euc2)‖} := by
    rintro _ ⟨p, hp, rfl⟩
    rw [hMal_eq_Mfl p (Or.inl hp)]
    let q : StandardHandle := (⟨flipEuc2 flip_b p.1.1, by rw [mem_closedBall_zero_iff, flipEuc2_norm]; exact mem_closedBall_zero_iff.mp p.1.2⟩, p.2)
    refine ⟨q, by change 2 / 3 ≤ ‖flipEuc2 flip_b p.1.1‖; rw [flipEuc2_norm]; exact hp, ?_⟩
    rw [← D_merid.disc.extMap_eq q]; change D_merid.disc.extMap (handleToEuc4 q) = D_merid.disc.extMap (flipU4 flip_b (handleToEuc4 p))
    simp [flipU4, handleToEuc4, q]
  have hDisj_C : Disjoint (F.extMap '' (euc2ProdToEuc4 '' (K_arc ×ˢ Metric.ball (0 : Euc 2) r_out))) C_avoid :=
    hr_sep_C_disj.mono_left (Set.image_mono (Set.image_mono (Set.prod_mono_right (Metric.ball_subset_ball
      (hr_out_lt_sep.le.trans (((min_le_right _ _).trans (min_le_left _ _)).trans (min_le_left _ _)))))))
  have hDisj_V : Disjoint (F.extMap '' (euc2ProdToEuc4 '' (K_arc ×ˢ Metric.ball (0 : Euc 2) r_out))) V_s0 :=
    hr_sep_V_disj.mono_left (Set.image_mono (Set.image_mono (Set.prod_mono_right (Metric.ball_subset_ball
      (hr_out_lt_sep.le.trans (((min_le_right _ _).trans (min_le_left _ _)).trans (min_le_right _ _)))))))
  -- Package ALL conclusions!
  refine ⟨D', flip_b, D_cz, F_cap, ρ₀, δ_s, r_in, r_out, K_arc, Φ_pipe '' U_pipe, V_s0,
    hρ₀_pos, le_min hρ₀_le_cap hρ₀_le_qtr, hcl_open, hδs0, hδs8, hr_in_pos, hr_in_lt, hr_out_le,
    hK_arc_cpt, hK_arc_sub,
    ⟨0, ⟨⟨by change -δ_arc ≤ (0 : Euc 2) 0; simp only [PiLp.zero_apply]; linarith only [hδ_arc],
          by change (0 : Euc 2) 0 ≤ 1 + δ_arc; simp only [PiLp.zero_apply]; linarith only [hδ_arc]⟩, by simp [hr_t.le]⟩, hΦfl_0⟩,
    ⟨WithLp.toLp 2 ![1, 0], ⟨⟨by change -δ_arc ≤ 1; linarith only [hδ_arc], by change (1 : ℝ) ≤ 1 + δ_arc; linarith only [hδ_arc]⟩,
      by change |(0 : ℝ)| ≤ r_t; simpa using hr_t.le⟩, hΦfl_1⟩,
    hUtube_sub, hDisj_C, hVs0_open, hVs0_sub, hBdy_Vs0, hVs0_disj_C, hDisj_V.mono_left hUtube_sub,
    hflip_b_sign,
    hCz_rng_fl.trans (D_contr.flipU_range_eq flip_b),
    hCz_core_rng_fl.trans (by
      ext m; constructor
      · rintro ⟨u, rfl⟩
        let u' : ClosedD2 := ⟨flipEuc2 flip_b u.1, by rw [mem_closedBall_zero_iff, flipEuc2_norm]; exact mem_closedBall_zero_iff.mp u.2⟩
        refine ⟨u', ?_⟩
        change D_contr.disc.framing (u', ⟨0, mem_closedBall_self zero_le_one⟩) =
          C_fl.disc.framing (u, ⟨0, mem_closedBall_self zero_le_one⟩)
        rw [← D_contr.disc.extMap_eq (u', ⟨0, mem_closedBall_self zero_le_one⟩),
          ← C_fl.disc.extMap_eq (u, ⟨0, mem_closedBall_self zero_le_one⟩)]
        exact (D_contr.flipU_core_eq flip_b u.1).symm
      · rintro ⟨u, rfl⟩
        let u' : ClosedD2 := ⟨flipEuc2 flip_b u.1, by rw [mem_closedBall_zero_iff, flipEuc2_norm]; exact mem_closedBall_zero_iff.mp u.2⟩
        refine ⟨u', ?_⟩
        change C_fl.disc.framing (u', ⟨0, mem_closedBall_self zero_le_one⟩) =
          D_contr.disc.framing (u, ⟨0, mem_closedBall_self zero_le_one⟩)
        rw [← D_contr.disc.extMap_eq (u, ⟨0, mem_closedBall_self zero_le_one⟩),
          ← C_fl.disc.extMap_eq (u', ⟨0, mem_closedBall_self zero_le_one⟩)]
        have h := D_contr.flipU_core_eq flip_b u'.1
        change discCoreMap4D (D_contr.flipU flip_b).disc u'.1 = discCoreMap4D D_contr.disc u.1
        simpa [u', flipEuc2_involutive] using h),
    hCz_dp, hCz_fin, hCz_nt, hCz_bal, hD'_bij,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- Zone 1 exact core equality
    intro x hx; rw [hD'_out x hx, hDal_core]
  · -- Zone 1 `EventuallyEq` on `discCoreMap4D`
    intro x hx_open hx_gt
    have hO : IsOpen (OpenD2 ∩ {q : Euc 2 | ρ₀ < ‖q - y_D‖}) :=
      Metric.isOpen_ball.inter (isOpen_lt continuous_const (continuous_id.sub continuous_const).norm)
    filter_upwards [hO.mem_nhds ⟨hx_open, hx_gt⟩] with q ⟨hq_open, hq_gt⟩
    let q_cl : ClosedD2 := ⟨q, Metric.ball_subset_closedBall hq_open⟩
    change D'.extMap (handleToEuc4 (q_cl, ⟨0, mem_closedBall_self zero_le_one⟩)) =
      D.disc.extMap (handleToEuc4 (q_cl, ⟨0, mem_closedBall_self zero_le_one⟩))
    rw [D'.extMap_eq (q_cl, ⟨0, mem_closedBall_self zero_le_one⟩),
      D.disc.extMap_eq (q_cl, ⟨0, mem_closedBall_self zero_le_one⟩)]
    change D'.core q_cl = D.disc.core q_cl
    rw [hD'_out q_cl hq_gt.le, hDal_core]
  · -- Zone 3 `F_cap` formula
    exact hD'_in
  · -- Zone 3a exact `D_cz.disc.core`
    intro x hx
    have hx_lt : ‖(x : Euc 2) - y_D‖ < 1 / 2 * ρ₀ := by nlinarith only [hx, hδs0, hρ₀_pos, hρ₀_le_qtr]
    rw [hD'_in x hx_lt, hFcap_in _
      (by rw [euc4ToEuc2Prod_euc2ProdToEuc4, hy_sc_norm, div_le_iff₀ (half_pos hρ₀_pos)]; linarith only [hx])
      (by rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_zero]; exact zero_lt_one)]
    rw [euc4ToEuc2Prod_euc2ProdToEuc4, normalTubeSignCLE_zero]; rfl
  · -- Zone 3a `EventuallyEq` on `discCoreMap4D`
    intro x hx
    have hO : IsOpen {q : Euc 2 | ‖q - y_D‖ < (1 - δ_s) * (1 / 2 * ρ₀ ^ 2)} :=
      isOpen_lt (continuous_id.sub continuous_const).norm continuous_const
    filter_upwards [hO.mem_nhds hx] with q hq
    have hq_lt : ‖q - y_D‖ < 1 / 2 * ρ₀ := by nlinarith only [hq, hδs0, hρ₀_pos, hρ₀_le_qtr]
    have hq_cl_mem : q ∈ ClosedD2 := Metric.ball_subset_closedBall (hcl_open (by rw [Metric.mem_closedBall, dist_eq_norm]; linarith only [hq_lt, hρ₀_pos]))
    let q_cl : ClosedD2 := ⟨q, hq_cl_mem⟩
    change D'.extMap (handleToEuc4 (q_cl, ⟨0, mem_closedBall_self zero_le_one⟩)) = _
    rw [D'.extMap_eq (q_cl, ⟨0, mem_closedBall_self zero_le_one⟩)]
    change D'.core q_cl = discCoreMap4D D_cz.disc _
    rw [hD'_in q_cl hq_lt, hFcap_in _
      (by rw [euc4ToEuc2Prod_euc2ProdToEuc4, hy_sc_norm, div_le_iff₀ (half_pos hρ₀_pos)]; linarith only [hq])
      (by rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_zero]; exact zero_lt_one)]
    rw [euc4ToEuc2Prod_euc2ProdToEuc4, normalTubeSignCLE_zero]; rfl
  · -- Zone 3 seam `V_s0`
    intro x hlo hhi
    have hx_lt : ‖(x : Euc 2) - y_D‖ < 1 / 2 * ρ₀ := by nlinarith only [hhi, hρ₀_pos, hρ₀_le_qtr]
    rw [hD'_in x hx_lt]
    exact hFcap_Vs _
      (by rw [euc4ToEuc2Prod_euc2ProdToEuc4, hy_sc_norm, le_div_iff₀ (half_pos hρ₀_pos)]; linarith only [hlo])
      (by rw [euc4ToEuc2Prod_euc2ProdToEuc4, hy_sc_norm, div_le_iff₀ (half_pos hρ₀_pos)]; linarith only [hhi])
      (by rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_zero]; norm_num)
  · -- Zone 3 outer-seam collar `D_merid '' {2/3 ≤ ‖p.1‖}`
    intro x hlo hhi
    have hx_lt : ‖(x : Euc 2) - y_D‖ < 1 / 2 * ρ₀ := by nlinarith only [hhi, hρ₀_pos, hρ₀_le_qtr]
    rw [hD'_in x hx_lt]
    exact hMcol_al_sub (hFcap_col _
      (by rw [euc4ToEuc2Prod_euc2ProdToEuc4, hy_sc_norm, le_div_iff₀ (half_pos hρ₀_pos)]; linarith only [hlo])
      (by rw [euc4ToEuc2Prod_euc2ProdToEuc4, hy_sc_norm, div_le_iff₀ (half_pos hρ₀_pos)]; linarith only [hhi])
      (by rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_zero]; norm_num))
  · -- Zone 3b exact `D_merid` core
    intro x hlo hhi
    rw [hD'_in x hhi, hFcap_out _
      (by rw [euc4ToEuc2Prod_euc2ProdToEuc4, hy_sc_norm, le_div_iff₀ (half_pos hρ₀_pos)]; linarith only [hlo])
      (by rw [euc4ToEuc2Prod_euc2ProdToEuc4, hy_sc_norm, div_lt_iff₀ (half_pos hρ₀_pos)]; linarith only [hhi, hρ₀_pos])
      (by rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_zero]; exact zero_lt_one)]
    rw [euc4ToEuc2Prod_euc2ProdToEuc4, normalTubeSignCLE_zero]
    set q : Euc 2 := ρ₀ • circleInv2D ((ρ₀ / 2)⁻¹ • ((x : Euc 2) - y_D))
    have hq_cl : q ∈ ClosedD2 := by
      have hy_pos : 0 < ‖(ρ₀ / 2)⁻¹ • ((x : Euc 2) - y_D)‖ := by
        rw [hy_sc_norm]; exact div_pos (by nlinarith only [hlo, hρ₀_pos]) (half_pos hρ₀_pos)
      rw [mem_closedBall_zero_iff]; dsimp only [q]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hρ₀_pos, circleInv2D_norm (norm_pos_iff.mp hy_pos),
        hy_sc_norm, inv_div, ← mul_div_assoc]
      rw [div_le_one (by nlinarith only [hlo, hρ₀_pos])]; nlinarith only [hlo, hρ₀_pos]
    let q_c : ClosedD2 := ⟨q, hq_cl⟩
    change M_al.disc.extMap (handleToEuc4 (q_c, ⟨0, mem_closedBall_self zero_le_one⟩)) = _
    rw [M_al.disc.extMap_eq]; change M_al.disc.core q_c = _
    rw [congrArg (fun f : C(ClosedD2, M) => f q_c) hMal_core]
    change M_fl.disc.framing (q_c, ⟨0, mem_closedBall_self zero_le_one⟩) = _
    rw [← M_fl.disc.extMap_eq (q_c, ⟨0, mem_closedBall_self zero_le_one⟩)]
    exact hMfl_core q
  · -- Zone 3b `EventuallyEq` on `discCoreMap4D`
    intro x hlo hhi
    have hO : IsOpen {q : Euc 2 | 5 / 8 * ρ₀ ^ 2 < ‖q - y_D‖ ∧ ‖q - y_D‖ < 1 / 2 * ρ₀} :=
      (isOpen_lt continuous_const (continuous_id.sub continuous_const).norm).inter
        (isOpen_lt (continuous_id.sub continuous_const).norm continuous_const)
    filter_upwards [hO.mem_nhds ⟨hlo, hhi⟩] with q ⟨hq_lo, hq_hi⟩
    have hq_cl_mem : q ∈ ClosedD2 := Metric.ball_subset_closedBall (hcl_open (by rw [Metric.mem_closedBall, dist_eq_norm]; linarith only [hq_hi, hρ₀_pos]))
    let q_cl : ClosedD2 := ⟨q, hq_cl_mem⟩
    change D'.extMap (handleToEuc4 (q_cl, ⟨0, mem_closedBall_self zero_le_one⟩)) = _
    rw [D'.extMap_eq (q_cl, ⟨0, mem_closedBall_self zero_le_one⟩)]
    change D'.core q_cl = _
    rw [hD'_in q_cl hq_hi, hFcap_out _
      (by rw [euc4ToEuc2Prod_euc2ProdToEuc4, hy_sc_norm, le_div_iff₀ (half_pos hρ₀_pos)]; linarith only [hq_lo])
      (by rw [euc4ToEuc2Prod_euc2ProdToEuc4, hy_sc_norm, div_lt_iff₀ (half_pos hρ₀_pos)]; linarith only [hq_hi, hρ₀_pos])
      (by rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_zero]; exact zero_lt_one)]
    rw [euc4ToEuc2Prod_euc2ProdToEuc4, normalTubeSignCLE_zero]
    set u : Euc 2 := ρ₀ • circleInv2D ((ρ₀ / 2)⁻¹ • (q - y_D))
    have hu_cl : u ∈ ClosedD2 := by
      have hy_pos : 0 < ‖(ρ₀ / 2)⁻¹ • (q - y_D)‖ := by
        rw [hy_sc_norm]; exact div_pos (by nlinarith only [hq_lo, hρ₀_pos]) (half_pos hρ₀_pos)
      rw [mem_closedBall_zero_iff]; dsimp only [u]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hρ₀_pos, circleInv2D_norm (norm_pos_iff.mp hy_pos),
        hy_sc_norm, inv_div, ← mul_div_assoc]
      rw [div_le_one (by nlinarith only [hq_lo, hρ₀_pos])]; nlinarith only [hq_lo, hρ₀_pos]
    let u_c : ClosedD2 := ⟨u, hu_cl⟩
    change M_al.disc.extMap (handleToEuc4 (u_c, ⟨0, mem_closedBall_self zero_le_one⟩)) = _
    rw [M_al.disc.extMap_eq]; change M_al.disc.core u_c = _
    rw [congrArg (fun f : C(ClosedD2, M) => f u_c) hMal_core]
    change M_fl.disc.framing (u_c, ⟨0, mem_closedBall_self zero_le_one⟩) = _
    rw [← M_fl.disc.extMap_eq (u_c, ⟨0, mem_closedBall_self zero_le_one⟩)]
    exact hMfl_core u
  · -- Zone 3b `InjOn`
    intro x₁ hx₁ x₂ hx₂ hEq
    rw [hD'_in x₁ hx₁.2, hD'_in x₂ hx₂.2] at hEq
    have hu₁ : (ρ₀ / 2)⁻¹ • ((x₁ : Euc 2) - y_D) ∈ {u : Euc2 | (1 / 2 : ℝ) * ρ₀ ≤ ‖u‖ ∧ ‖u‖ ≤ 1} :=
      ⟨by rw [hy_sc_norm, le_div_iff₀ (half_pos hρ₀_pos)]; linarith only [hx₁.1],
       by rw [hy_sc_norm, div_le_one (half_pos hρ₀_pos)]; linarith only [hx₁.2]⟩
    have hu₂ : (ρ₀ / 2)⁻¹ • ((x₂ : Euc 2) - y_D) ∈ {u : Euc2 | (1 / 2 : ℝ) * ρ₀ ≤ ‖u‖ ∧ ‖u‖ ≤ 1} :=
      ⟨by rw [hy_sc_norm, le_div_iff₀ (half_pos hρ₀_pos)]; linarith only [hx₂.1],
       by rw [hy_sc_norm, div_le_one (half_pos hρ₀_pos)]; linarith only [hx₂.2]⟩
    have hEq_u := hFcap_inj_core hu₁ hu₂ hEq
    apply Subtype.ext
    exact sub_left_inj.mp (smul_right_injective (Euc 2) (inv_ne_zero (half_pos hρ₀_pos).ne') hEq_u)
  · -- Zone 3a disjoint from Zone 3b
    rw [Set.disjoint_left]
    rintro _ ⟨x₁, hx₁, rfl⟩ ⟨x₂, hx₂, hEq⟩
    have hx₁' : ‖(x₁ : Euc 2) - y_D‖ < 1 / 4 * ρ₀ ^ 2 := hx₁
    have hx₁_lt : ‖(x₁ : Euc 2) - y_D‖ < 1 / 2 * ρ₀ := by nlinarith only [hx₁', hρ₀_pos, hρ₀_le_qtr]
    rw [hD'_in x₁ hx₁_lt] at hEq; rw [hD'_in x₂ hx₂.2] at hEq
    exact Set.disjoint_left.mp hFcap_disj
      ⟨euc2ProdToEuc4 ((ρ₀ / 2)⁻¹ • ((x₁ : Euc 2) - y_D), 0),
       ⟨by rw [euc4ToEuc2Prod_euc2ProdToEuc4, hy_sc_norm, div_lt_iff₀ (half_pos hρ₀_pos)]; linarith only [hx₁'],
        by rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_zero]; norm_num⟩, rfl⟩
      ⟨euc2ProdToEuc4 ((ρ₀ / 2)⁻¹ • ((x₂ : Euc 2) - y_D), 0),
       ⟨by rw [euc4ToEuc2Prod_euc2ProdToEuc4, hy_sc_norm, le_div_iff₀ (half_pos hρ₀_pos)]; linarith only [hx₂.1],
        by rw [euc4ToEuc2Prod_euc2ProdToEuc4, hy_sc_norm, div_le_one (half_pos hρ₀_pos)]; linarith only [hx₂.2],
        by rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_zero]; norm_num⟩, hEq⟩
  · -- Zone 2 `InjOn`
    intro x₁ hx₁ x₂ hx₂ hEq
    rw [hD'_tube x₁ hx₁.1 hx₁.2, hD'_tube x₂ hx₂.1 hx₂.2] at hEq
    set u₁ : Euc 2 := ρ₀⁻¹ • ((x₁ : Euc 2) - y_D)
    set u₂ : Euc 2 := ρ₀⁻¹ • ((x₂ : Euc 2) - y_D)
    have hu₁_norm : ‖u₁‖ = ρ₀⁻¹ * ‖(x₁ : Euc 2) - y_D‖ := by dsimp only [u₁]; rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hρ₀_pos]
    have hu₂_norm : ‖u₂‖ = ρ₀⁻¹ * ‖(x₂ : Euc 2) - y_D‖ := by dsimp only [u₂]; rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hρ₀_pos]
    have hu₁_Icc : ‖u₁‖ ∈ Set.Icc (1 / 2 : ℝ) 1 :=
      ⟨by rw [hu₁_norm, inv_mul_eq_div, le_div_iff₀ hρ₀_pos]; linarith only [hx₁.1],
       by rw [hu₁_norm, inv_mul_eq_div, div_le_one hρ₀_pos]; linarith only [hx₁.2]⟩
    have hu₂_Icc : ‖u₂‖ ∈ Set.Icc (1 / 2 : ℝ) 1 :=
      ⟨by rw [hu₂_norm, inv_mul_eq_div, le_div_iff₀ hρ₀_pos]; linarith only [hx₂.1],
       by rw [hu₂_norm, inv_mul_eq_div, div_le_one hρ₀_pos]; linarith only [hx₂.2]⟩
    have hm1 := modelFramedTube4D_mem_pipeBox hη_pos hη_8 hη_s hη_rt hu₁_Icc.1 hu₁_Icc.2 (by simp : ‖(0 : Euc 2)‖ ^ 2 ≤ 2)
    have hm2 := modelFramedTube4D_mem_pipeBox hη_pos hη_8 hη_s hη_rt hu₂_Icc.1 hu₂_Icc.2 (by simp : ‖(0 : Euc 2)‖ ^ 2 ≤ 2)
    have hmt_eq : modelFramedTube4D η (euc2ProdToEuc4 (u₁, 0)) = modelFramedTube4D η (euc2ProdToEuc4 (u₂, 0)) :=
      hΦ_pipe_inj ⟨hm1.1, hm1.2.1, hm1.2.2.1, hm1.2.2.2.2⟩ ⟨hm2.1, hm2.2.1, hm2.2.2.1, hm2.2.2.2.2⟩ hEq
    have hS_eq : tubeProfileS ‖u₁‖ = tubeProfileS ‖u₂‖ := by
      simpa [modelFramedTube4D, euc4ToEuc2Prod_euc2ProdToEuc4] using congrArg (fun z : Euc4 => (euc4ToEuc2Prod z).1 0) hmt_eq
    have hvec_eq : (tubeProfileR ‖u₁‖ / ‖u₁‖) • u₁ = (tubeProfileR ‖u₂‖ / ‖u₂‖) • u₂ := by
      simpa [modelFramedTube4D, euc4ToEuc2Prod_euc2ProdToEuc4] using congrArg (fun z : Euc4 => (euc4ToEuc2Prod z).2) hmt_eq
    have hR1_pos : 0 < tubeProfileR ‖u₁‖ := by linarith only [tubeProfileR_ge_half hu₁_Icc.1 hu₁_Icc.2]
    have hR2_pos : 0 < tubeProfileR ‖u₂‖ := by linarith only [tubeProfileR_ge_half hu₂_Icc.1 hu₂_Icc.2]
    have hu1_pos : 0 < ‖u₁‖ := by linarith only [hu₁_Icc.1]
    have hu2_pos : 0 < ‖u₂‖ := by linarith only [hu₂_Icc.1]
    have hR_eq : tubeProfileR ‖u₁‖ = tubeProfileR ‖u₂‖ := by
      have hn := congrArg norm hvec_eq; simp only [norm_smul, Real.norm_eq_abs] at hn
      rw [abs_of_pos (div_pos hR1_pos hu1_pos), abs_of_pos (div_pos hR2_pos hu2_pos),
        div_mul_cancel₀ _ hu1_pos.ne', div_mul_cancel₀ _ hu2_pos.ne'] at hn; exact hn
    have hnorm_eq : ‖u₁‖ = ‖u₂‖ := tubeProfile_injOn hu₁_Icc hu₂_Icc (Prod.ext hS_eq hR_eq)
    have hu_eq : u₁ = u₂ := by
      rw [hR_eq, hnorm_eq] at hvec_eq; exact smul_right_injective (Euc 2) (div_pos hR2_pos hu2_pos).ne' hvec_eq
    exact Subtype.ext (sub_left_inj.mp (smul_right_injective (Euc 2) (inv_ne_zero hρ₀_pos.ne') hu_eq))
  · -- Zone 2 core in `U_tube`
    intro x hx1 hx2; rw [hD'_tube x hx1 hx2]
    set u : Euc 2 := ρ₀⁻¹ • ((x : Euc 2) - y_D)
    have hu_norm : ‖u‖ = ρ₀⁻¹ * ‖(x : Euc 2) - y_D‖ := by dsimp only [u]; rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hρ₀_pos]
    have hm := modelFramedTube4D_mem_pipeBox hη_pos hη_8 hη_s hη_rt
      (by rw [hu_norm, inv_mul_eq_div, le_div_iff₀ hρ₀_pos]; linarith only [hx1])
      (by rw [hu_norm, inv_mul_eq_div, div_le_one hρ₀_pos]; linarith only [hx2])
      (by simp : ‖(0 : Euc 2)‖ ^ 2 ≤ 2)
    exact ⟨_, ⟨hm.1, hm.2.1, hm.2.2.1, hm.2.2.2.2⟩, rfl⟩
  · -- Zone 2 disjoint from Zone 1 (`D.disc.core x₂` for `ρ₀ ≤ ‖x₂ - y_D‖`)
    intro x₁ x₂ hx₁_lo hx₁_hi hx₂_lo hEq
    by_cases hnear : ‖(x₂ : Euc 2) - y_D‖ < 2 * ρ_str
    · rw [hD'_tube x₁ hx₁_lo hx₁_hi] at hEq
      set u₁ : Euc 2 := ρ₀⁻¹ • ((x₁ : Euc 2) - y_D)
      have hu₁_norm : ‖u₁‖ = ρ₀⁻¹ * ‖(x₁ : Euc 2) - y_D‖ := by dsimp only [u₁]; rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hρ₀_pos]
      have hu₁_Icc : ‖u₁‖ ∈ Set.Icc (1 / 2 : ℝ) 1 :=
        ⟨by rw [hu₁_norm, inv_mul_eq_div, le_div_iff₀ hρ₀_pos]; linarith only [hx₁_lo],
         by rw [hu₁_norm, inv_mul_eq_div, div_le_one hρ₀_pos]; linarith only [hx₁_hi]⟩
      have hm1 := modelFramedTube4D_mem_pipeBox hη_pos hη_8 hη_s hη_rt hu₁_Icc.1 hu₁_Icc.2 (by simp : ‖(0 : Euc 2)‖ ^ 2 ≤ 2)
      set y₁ := modelFramedTube4D η (euc2ProdToEuc4 (u₁, 0))
      have hq1_in : ((euc4ToEuc2Prod y₁).1, ρ₀ • (euc4ToEuc2Prod y₁).2) ∈ U_str :=
        hpipe_to_str y₁ ⟨hm1.1, hm1.2.1, hm1.2.2.1, hm1.2.2.2.2⟩
      have hq2_in : ((0 : Euc 2), (x₂ : Euc 2) - y_D) ∈ U_str :=
        ⟨by change -δ_arc / 2 < 0; linarith only [hδ_arc], by change (0 : ℝ) < 1 + δ_arc / 2; linarith only [hδ_arc],
         by change |(0 : ℝ)| < r_t / 2; simpa using hr_t, hnear⟩
      have hD2_eq : D.disc.core x₂ = Ξ_str (0, (x₂ : Euc 2) - y_D) := by
        rw [hΞ_str_0 _ (hnear.trans h2ρ_str_α), add_sub_cancel]
        exact (D.disc.extMap_eq (x₂, ⟨0, mem_closedBall_self zero_le_one⟩)).symm
      rw [hD2_eq] at hEq
      have hpair := hΞ_str_inj hq1_in hq2_in hEq
      have hS0 : tubeProfileS ‖u₁‖ = 0 := by
        simpa [y₁, modelFramedTube4D, euc4ToEuc2Prod_euc2ProdToEuc4] using congrArg (fun v : Euc 2 => v 0) (Prod.mk.inj hpair).1
      have hu₁_ge15 : 15 / 16 ≤ ‖u₁‖ := by
        by_contra hlt; push Not at hlt
        have h1 : Real.smoothTransition ((8 / 3 : ℝ) * (‖u₁‖ - 9 / 16)) < 1 := by
          by_cases h9 : ‖u₁‖ ≤ 9 / 16
          · rw [Real.smoothTransition.zero_of_nonpos (by linarith only [h9])]; norm_num
          · push Not at h9
            have hst : StrictMonoOn Real.smoothTransition (Set.Icc 0 1) :=
              strictMonoOn_of_deriv_pos (convex_Icc 0 1) (Real.smoothTransition.contDiff (n := 1)).continuous.continuousOn fun t ht => by
                rw [interior_Icc] at ht; exact deriv_smoothTransition_pos ht.1 ht.2
            have hlt' := hst ⟨by linarith only [h9], by linarith only [hlt]⟩ ⟨zero_le_one, le_rfl⟩ (by linarith only [hlt] : (8 / 3 : ℝ) * (‖u₁‖ - 9 / 16) < 1)
            rwa [Real.smoothTransition.one_of_one_le le_rfl] at hlt'
        unfold tubeProfileS at hS0; linarith only [h1, hS0]
      have hR_eq : tubeProfileR ‖u₁‖ = ‖u₁‖ := tubeProfileR_on_right hu₁_ge15
      have hvec_eq : (x₁ : Euc 2) - y_D = (x₂ : Euc 2) - y_D := by
        have h2 := (Prod.mk.inj hpair).2
        simp only [y₁, modelFramedTube4D, euc4ToEuc2Prod_euc2ProdToEuc4, PiLp.zero_apply, mul_zero, zero_mul, add_zero] at h2
        rw [hR_eq, div_self (by linarith only [hu₁_Icc.1]), one_smul] at h2
        dsimp only [u₁] at h2; rwa [smul_smul, mul_inv_cancel₀ hρ₀_pos.ne', one_smul] at h2
      rw [hvec_eq] at hx₁_hi; linarith only [hx₁_hi, hx₂_lo]
    · push Not at hnear
      obtain ⟨x_F, hx_F, b_F, _, hb_hi, hx1_eq⟩ := htube_shell x₁ hx₁_lo hx₁_hi
      rw [hx1_eq] at hEq
      have hr_le : r_out ≤ r_sep_D :=
        hr_out_lt_sep.le.trans ((((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_left _ _))
      exact Set.disjoint_left.mp hr_sep_D_disj
        ⟨euc2ProdToEuc4 (x_F, b_F), ⟨(x_F, b_F), ⟨hx_F, mem_ball_zero_iff.mpr (hb_hi.trans_le hr_le)⟩, rfl⟩, rfl⟩
        ⟨x₂, hnear, hEq.symm⟩
  · -- Zone 2 disjoint from Zone 3 (`D'.core x₂` for `‖x₂ - y_D‖ < 1/2 * ρ₀`)
    intro x₁ x₂ hx₁_lo hx₁_hi hx₂_lt hEq
    have hr_Z3 : r_out ≤ r_sep_Z3 :=
      hr_out_lt_sep.le.trans ((((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_right _ _))
    by_cases h3a : ‖(x₂ : Euc 2) - y_D‖ ≤ (1 - δ_s) * (1 / 2 * ρ₀ ^ 2)
    · obtain ⟨x_F, hx_F, b_F, _, hb_hi, hx1_eq⟩ := htube_shell x₁ hx₁_lo hx₁_hi
      rw [hx1_eq, hD'_in x₂ hx₂_lt, hFcap_in _
        (by rw [euc4ToEuc2Prod_euc2ProdToEuc4, hy_sc_norm, div_le_iff₀ (half_pos hρ₀_pos)]; linarith only [h3a])
        (by rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_zero]; exact zero_lt_one)] at hEq
      rw [euc4ToEuc2Prod_euc2ProdToEuc4, normalTubeSignCLE_zero] at hEq
      have hmem_C : D_cz.disc.extMap (euc2ProdToEuc4 (ρ₀⁻¹ • ((ρ₀ / 2)⁻¹ • ((x₂ : Euc 2) - y_D)), 0)) ∈ Set.range D_contr.disc.core := by
        have hnorm_u : ‖ρ₀⁻¹ • ((ρ₀ / 2)⁻¹ • ((x₂ : Euc 2) - y_D))‖ ≤ 1 := by
          rw [norm_smul, hy_sc_norm, Real.norm_eq_abs, abs_inv, abs_of_pos hρ₀_pos, inv_mul_eq_div, div_div,
            div_le_one (by positivity)]
          nlinarith only [h3a, hδs0, hρ₀_pos]
        let u_c : ClosedD2 := ⟨ρ₀⁻¹ • ((ρ₀ / 2)⁻¹ • ((x₂ : Euc 2) - y_D)), mem_closedBall_zero_iff.mpr hnorm_u⟩
        have h1 : D_cz.disc.extMap (euc2ProdToEuc4 (ρ₀⁻¹ • ((ρ₀ / 2)⁻¹ • ((x₂ : Euc 2) - y_D)), 0)) = D_cz.disc.core u_c :=
          D_cz.disc.extMap_eq (u_c, ⟨0, mem_closedBall_self zero_le_one⟩)
        rw [h1]
        have hmem_fl : D_cz.disc.core u_c ∈ Set.range C_fl.disc.core := hCz_core_rng_fl ▸ ⟨u_c, rfl⟩
        rcases hmem_fl with ⟨w, hw⟩; rw [← hw]
        let w' : ClosedD2 := ⟨flipEuc2 flip_b w.1, by rw [mem_closedBall_zero_iff, flipEuc2_norm]; exact mem_closedBall_zero_iff.mp w.2⟩
        refine ⟨w', ?_⟩
        change D_contr.disc.framing (w', ⟨0, mem_closedBall_self zero_le_one⟩) =
          C_fl.disc.framing (w, ⟨0, mem_closedBall_self zero_le_one⟩)
        rw [← D_contr.disc.extMap_eq (w', ⟨0, mem_closedBall_self zero_le_one⟩),
          ← C_fl.disc.extMap_eq (w, ⟨0, mem_closedBall_self zero_le_one⟩)]
        exact (D_contr.flipU_core_eq flip_b w.1).symm
      exact Set.disjoint_left.mp hr_sep_Z3_disj
        ⟨euc2ProdToEuc4 (x_F, b_F), ⟨(x_F, b_F), ⟨hx_F, mem_ball_zero_iff.mpr (hb_hi.trans_le hr_Z3)⟩, rfl⟩, rfl⟩
        (Or.inr (hEq.symm ▸ hmem_C))
    · push Not at h3a
      by_cases h3s : ‖(x₂ : Euc 2) - y_D‖ ≤ 1 / 2 * ρ₀ ^ 2
      · obtain ⟨x_F, hx_F, b_F, _, hb_hi, hx1_eq⟩ := htube_shell x₁ hx₁_lo hx₁_hi
        have hmem_V : D'.core x₂ ∈ V_s0 := by
          rw [hD'_in x₂ hx₂_lt]
          exact hFcap_Vs _
            (by rw [euc4ToEuc2Prod_euc2ProdToEuc4, hy_sc_norm, le_div_iff₀ (half_pos hρ₀_pos)]; linarith only [h3a])
            (by rw [euc4ToEuc2Prod_euc2ProdToEuc4, hy_sc_norm, div_le_iff₀ (half_pos hρ₀_pos)]; linarith only [h3s])
            (by rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_zero]; norm_num)
        exact Set.disjoint_left.mp hDisj_V
          ⟨euc2ProdToEuc4 (x_F, b_F), ⟨(x_F, b_F), ⟨hx_F, mem_ball_zero_iff.mpr hb_hi⟩, rfl⟩, rfl⟩
          (hx1_eq ▸ hEq ▸ hmem_V)
      · push Not at h3s
        by_cases h3c : ‖(x₂ : Euc 2) - y_D‖ ≤ 5 / 8 * ρ₀ ^ 2
        · obtain ⟨x_F, hx_F, b_F, _, hb_hi, hx1_eq⟩ := htube_shell x₁ hx₁_lo hx₁_hi
          have hmem_col : D'.core x₂ ∈ S_M_col := by
            rw [hD'_in x₂ hx₂_lt]
            exact hMcol_al_sub (hFcap_col _
              (by rw [euc4ToEuc2Prod_euc2ProdToEuc4, hy_sc_norm, le_div_iff₀ (half_pos hρ₀_pos)]; linarith only [h3s])
              (by rw [euc4ToEuc2Prod_euc2ProdToEuc4, hy_sc_norm, div_le_iff₀ (half_pos hρ₀_pos)]; linarith only [h3c])
              (by rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_zero]; norm_num))
          exact Set.disjoint_left.mp hr_sep_Z3_disj
            ⟨euc2ProdToEuc4 (x_F, b_F), ⟨(x_F, b_F), ⟨hx_F, mem_ball_zero_iff.mpr (hb_hi.trans_le hr_Z3)⟩, rfl⟩, rfl⟩
            (Or.inl (Or.inr (hx1_eq ▸ hEq ▸ hmem_col)))
        · push Not at h3c
          -- Here `D'.core x₂ = M_fl.disc.core q` with `ρ₀ < ‖q‖ ≤ 4/5`!
          set y₂ : Euc 2 := (ρ₀ / 2)⁻¹ • ((x₂ : Euc 2) - y_D)
          have hy₂_pos : 0 < ‖y₂‖ := by dsimp only [y₂]; rw [hy_sc_norm]; exact div_pos (by nlinarith only [h3c, hρ₀_pos]) (half_pos hρ₀_pos)
          have hy₂_lt1 : ‖y₂‖ < 1 := by dsimp only [y₂]; rw [hy_sc_norm, div_lt_one (half_pos hρ₀_pos)]; linarith only [hx₂_lt]
          set q : Euc 2 := ρ₀ • circleInv2D y₂
          have hq_norm : ‖q‖ = ρ₀ / ‖y₂‖ := by
            dsimp only [q]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos hρ₀_pos, circleInv2D_norm (norm_pos_iff.mp hy₂_pos), ← div_eq_mul_inv]
          have hq_gt_ρ₀ : ρ₀ < ‖q‖ := by rw [hq_norm, lt_div_iff₀ hy₂_pos]; nlinarith only [hy₂_lt1, hρ₀_pos]
          have hq_le1 : ‖q‖ ≤ 1 := by
            rw [hq_norm, div_le_one hy₂_pos]; dsimp only [y₂]; rw [hy_sc_norm, le_div_iff₀ (half_pos hρ₀_pos)]; nlinarith only [h3c, hρ₀_pos]
          let q_c : ClosedD2 := ⟨q, mem_closedBall_zero_iff.mpr hq_le1⟩
          have hD'2_eq : D'.core x₂ = M_fl.disc.core q_c := by
            rw [hD'_in x₂ hx₂_lt, hFcap_out _
              (by rw [euc4ToEuc2Prod_euc2ProdToEuc4, hy_sc_norm, le_div_iff₀ (half_pos hρ₀_pos)]; linarith only [h3c])
              (by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; linarith only [hy₂_lt1])
              (by rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_zero]; exact zero_lt_one)]
            rw [euc4ToEuc2Prod_euc2ProdToEuc4, normalTubeSignCLE_zero]
            change M_al.disc.extMap (handleToEuc4 (q_c, ⟨0, mem_closedBall_self zero_le_one⟩)) = _
            rw [M_al.disc.extMap_eq]; exact congrArg (fun f : C(ClosedD2, M) => f q_c) hMal_core
          rw [hD'2_eq] at hEq
          by_cases hfar : 2 * ρ_str ≤ ‖q‖
          · obtain ⟨x_F, hx_F, b_F, _, hb_hi, hx1_eq⟩ := htube_shell x₁ hx₁_lo hx₁_hi
            rw [hx1_eq] at hEq
            exact Set.disjoint_left.mp hr_sep_Z3_disj
              ⟨euc2ProdToEuc4 (x_F, b_F), ⟨(x_F, b_F), ⟨hx_F, mem_ball_zero_iff.mpr (hb_hi.trans_le hr_Z3)⟩, rfl⟩, rfl⟩
              (Or.inl (Or.inl ⟨q_c, hfar, hEq.symm⟩))
          · push Not at hfar
            rw [hD'_tube x₁ hx₁_lo hx₁_hi] at hEq
            set u₁ : Euc 2 := ρ₀⁻¹ • ((x₁ : Euc 2) - y_D)
            have hu₁_norm : ‖u₁‖ = ρ₀⁻¹ * ‖(x₁ : Euc 2) - y_D‖ := by dsimp only [u₁]; rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hρ₀_pos]
            have hu₁_Icc : ‖u₁‖ ∈ Set.Icc (1 / 2 : ℝ) 1 :=
              ⟨by rw [hu₁_norm, inv_mul_eq_div, le_div_iff₀ hρ₀_pos]; linarith only [hx₁_lo],
               by rw [hu₁_norm, inv_mul_eq_div, div_le_one hρ₀_pos]; linarith only [hx₁_hi]⟩
            have hm1 := modelFramedTube4D_mem_pipeBox hη_pos hη_8 hη_s hη_rt hu₁_Icc.1 hu₁_Icc.2 (by simp : ‖(0 : Euc 2)‖ ^ 2 ≤ 2)
            set y₁ := modelFramedTube4D η (euc2ProdToEuc4 (u₁, 0))
            have hq1_in : ((euc4ToEuc2Prod y₁).1, ρ₀ • (euc4ToEuc2Prod y₁).2) ∈ U_str :=
              hpipe_to_str y₁ ⟨hm1.1, hm1.2.1, hm1.2.2.1, hm1.2.2.2.2⟩
            have hq2_in : (WithLp.toLp 2 ![1, 0], q) ∈ U_str :=
              ⟨by change -δ_arc / 2 < 1; linarith only [hδ_arc], by change (1 : ℝ) < 1 + δ_arc / 2; linarith only [hδ_arc],
               by change |(0 : ℝ)| < r_t / 2; simpa using hr_t, hfar⟩
            have hM2_eq : M_fl.disc.core q_c = Ξ_str (WithLp.toLp 2 ![1, 0], q) := by
              rw [hΞ_str_1 q (hfar.trans h2ρ_str_α)]
              exact (M_fl.disc.extMap_eq (q_c, ⟨0, mem_closedBall_self zero_le_one⟩)).symm
            rw [hM2_eq] at hEq
            have hpair := hΞ_str_inj hq1_in hq2_in hEq
            have hS1 : tubeProfileS ‖u₁‖ = 1 := by
              simpa [y₁, modelFramedTube4D, euc4ToEuc2Prod_euc2ProdToEuc4] using congrArg (fun v : Euc 2 => v 0) (Prod.mk.inj hpair).1
            have hu₁_le9 : ‖u₁‖ ≤ 9 / 16 := by
              by_contra hgt; push Not at hgt
              have h1 : 0 < Real.smoothTransition ((8 / 3 : ℝ) * (‖u₁‖ - 9 / 16)) := by
                by_cases h15 : 15 / 16 ≤ ‖u₁‖
                · rw [Real.smoothTransition.one_of_one_le (by linarith only [h15])]; norm_num
                · push Not at h15
                  have hst : StrictMonoOn Real.smoothTransition (Set.Icc 0 1) :=
                    strictMonoOn_of_deriv_pos (convex_Icc 0 1) (Real.smoothTransition.contDiff (n := 1)).continuous.continuousOn fun t ht => by
                      rw [interior_Icc] at ht; exact deriv_smoothTransition_pos ht.1 ht.2
                  have hgt' := hst ⟨le_rfl, zero_le_one⟩ ⟨by linarith only [hgt], by linarith only [h15]⟩ (by linarith only [hgt] : (0 : ℝ) < (8 / 3 : ℝ) * (‖u₁‖ - 9 / 16))
                  rwa [Real.smoothTransition.zero_of_nonpos le_rfl] at hgt'
              unfold tubeProfileS at hS1; linarith only [h1, hS1]
            have hR_eq : tubeProfileR ‖u₁‖ = 1 / (2 * ‖u₁‖) := tubeProfileR_on_left hu₁_le9
            have hnorm_q : ‖q‖ = ρ₀ / (2 * ‖u₁‖) := by
              have h2 := congrArg norm (Prod.mk.inj hpair).2
              simp only [y₁, modelFramedTube4D, euc4ToEuc2Prod_euc2ProdToEuc4, PiLp.zero_apply, mul_zero, zero_mul, add_zero] at h2
              have hu1_pos : 0 < ‖u₁‖ := by linarith only [hu₁_Icc.1]
              rw [hR_eq, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hρ₀_pos,
                abs_of_pos (by positivity : (0 : ℝ) < 1 / (2 * ‖u₁‖) / ‖u₁‖), div_mul_cancel₀ _ hu1_pos.ne'] at h2
              rw [← h2]; ring
            have hle_ρ₀ : ρ₀ / (2 * ‖u₁‖) ≤ ρ₀ := by
              rw [div_le_iff₀ (by linarith only [hu₁_Icc.1])]; nlinarith only [hu₁_Icc.1, hρ₀_pos]
            linarith only [hq_gt_ρ₀, hnorm_q, hle_ρ₀]
  · -- Zone 2 disjoint from ALL `F.core x₂`
    intro x₁ x₂ hx₁_lo hx₁_hi hEq
    obtain ⟨x_F, hx_F, b_F, hb_lo, hb_hi, hx1_eq⟩ := htube_shell x₁ hx₁_lo hx₁_hi
    rw [hx1_eq] at hEq
    by_cases hx2_in : x₂.1 ∈ U_outer_open
    · have hr_le : r_out ≤ r_v0_raw := hr_out_lt_sep.le.trans ((min_le_left _ _).trans (min_le_right _ _))
      have h1_mem : (x_F, b_F) ∈ K_outer ×ˢ Metric.ball (0 : Euc 2) r_v0_raw :=
        ⟨hK_arc_sub_outer hx_F, mem_ball_zero_iff.mpr (hb_hi.trans_le hr_le)⟩
      have h2_mem : (x₂.1, (0 : Euc 2)) ∈ K_outer ×ˢ Metric.ball (0 : Euc 2) r_v0_raw :=
        ⟨hUouter_sub_Kouter hx2_in, Metric.mem_ball_self hr_v0_raw_pos⟩
      have hEq' : F.extMap (euc2ProdToEuc4 (x_F, b_F)) = F.extMap (euc2ProdToEuc4 (x₂.1, 0)) :=
        hEq.trans (F.extMap_eq (x₂, ⟨0, mem_closedBall_self zero_le_one⟩)).symm
      have hb0 : b_F = 0 := (Prod.mk.inj (hr_v0_outer_inj h1_mem h2_mem hEq')).2
      rw [hb0, norm_zero] at hb_lo; linarith only [hb_lo, hr_in_pos]
    · have hr_le : r_out ≤ r_sep_F :=
        hr_out_lt_sep.le.trans (((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _))
      exact Set.disjoint_left.mp hr_sep_F_disj
        ⟨euc2ProdToEuc4 (x_F, b_F), ⟨(x_F, b_F), ⟨hx_F, mem_ball_zero_iff.mpr (hb_hi.trans_le hr_le)⟩, rfl⟩, rfl⟩
        ⟨x₂, hx2_in, hEq.symm⟩
  · -- Framing range containment
    refine hD'_rng.trans ?_
    rintro m ((h1 | h2) | h3)
    · exact Or.inl (Or.inl (Or.inl (Or.inl (hDal_rng h1))))
    · exact Or.inl (Or.inl (Or.inl (Or.inr h2)))
    · rcases hFcap_img_sub h3 with (hC | hM) | hV
      · exact Or.inl (Or.inl (Or.inr hC))
      · exact Or.inl (Or.inr hM)
      · exact Or.inr hV
  · -- Interior framing containment
    refine hD'_int.trans ?_
    rintro m ((h1 | h2) | h3)
    · exact Or.inl (Or.inl (Or.inl (Or.inl (hDal_int h1))))
    · exact Or.inl (Or.inl (Or.inl (Or.inr h2)))
    · rcases hFcap_img_sub h3 with (hC | hM) | hV
      · exact Or.inl (Or.inl (Or.inr hC))
      · exact Or.inl (Or.inr hM)
      · exact Or.inr hV
  · -- Exact outer collar preservation
    have hnorm5_lt1 : ‖y_D‖ + 5 * ρ_D < 1 := by
      let u_dir : Euc 2 := if y_D = 0 then WithLp.toLp 2 ![1, 0] else ‖y_D‖⁻¹ • y_D
      have hu_norm : ‖u_dir‖ = 1 := by
        by_cases hy0 : y_D = 0
        · simp [u_dir, hy0, EuclideanSpace.norm_eq]
        · simp [u_dir, hy0, norm_smul]
      have hpt_ball : y_D + (5 * ρ_D) • u_dir ∈ Metric.ball y_D R_D := by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
          abs_of_pos (by linarith only [hρD_pos]), hu_norm, mul_one]
        linarith only [hρD_lt, hR_D_pos]
      have hpt_lt1 : ‖y_D + (5 * ρ_D) • u_dir‖ < 1 := mem_ball_zero_iff.mp (hRD_open hpt_ball)
      have hpt_eq : ‖y_D + (5 * ρ_D) • u_dir‖ = ‖y_D‖ + 5 * ρ_D := by
        by_cases hy0 : y_D = 0
        · rw [hy0, zero_add, norm_zero, zero_add, norm_smul, Real.norm_eq_abs,
            abs_of_pos (by linarith only [hρD_pos]), hu_norm, mul_one]
        · have hsm : y_D + (5 * ρ_D) • u_dir = (1 + 5 * ρ_D * ‖y_D‖⁻¹) • y_D := by
            simp only [u_dir, hy0, ite_false, smul_smul, add_smul, one_smul]
          rw [hsm, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
          field_simp [norm_ne_zero_iff.mpr hy0]
      linarith only [hpt_lt1, hpt_eq]
    refine ⟨(1 + (‖y_D‖ + 5 * ρ_D)) / 2, by linarith only [hnorm5_lt1], fun p hp => ?_⟩
    have hdist5 : 5 * ρ_D ≤ ‖(p.1 : Euc 2) - y_D‖ := by
      have htri : ‖(p.1 : Euc 2)‖ - ‖y_D‖ ≤ ‖(p.1 : Euc 2) - y_D‖ := by
        have := norm_sub_norm_le (p.1 : Euc 2) y_D; linarith [le_abs_self (‖(p.1 : Euc 2)‖ - ‖y_D‖)]
      linarith only [htri, hp, hnorm5_lt1]
    rw [hD'_out_fr p (by linarith only [hdist5, hρ₀_le_D, hρD_pos])]
    rw [← D_al.extMap_eq p, ← D.disc.extMap_eq p]
    exact hDal_out p.1.1 p.2.1 hdist5

end GuidingArcTubeMain

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.disc_tube_along_guiding_arc_into_cap_4d

#print axioms Poincare4DModern.Core.exists_punctured_merid_contr_cap_ST
#print axioms Poincare4DModern.Core.bounded_smooth_tube_disc_into_cap
