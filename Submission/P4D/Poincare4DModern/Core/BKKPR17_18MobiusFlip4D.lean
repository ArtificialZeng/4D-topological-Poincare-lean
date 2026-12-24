import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR17_18SmoothSurgeryOps4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Smooth 4D Punctured Sphere-Like Grope `T_minus` & Parallel Copies (`BKKPR17_18TMinus4D`)

Implements Section 2.2 of Pillar 1B on top of `.olean`-cached `BKKPR17_18SmoothSurgeryOps4D`:
- **Section 1**: Exact normal-fiber reflection (`flipV2`, `flipV4`, `invPhiRad4D`,
  `SmoothCap4D.flipV`, `SmoothModelSurfaceStage4D.flipV`, `SmoothModelGrope4D.flipV`),
  preserving `bodyCarrier`, `capsCarrier`, and `openCapsCarrier` identically.
- **Section 2**: Exact Möbius disc automorphisms (`mobiusNeg2D`, `mobiusPos2D`, `mobiusPos2DInv`),
  `pantsHolePos32`, circle-preimage identities, and universal disc-automorphism grope
  reparametrization (`DiscAuto2D`, `SmoothModelGrope4D.reparamDiscAuto`).
- **Section 3**: Genuine smooth BKKPR Fig. 17.2 punctured sphere-like grope
  `puncturedSphereLikeGrope` (`T_minus : SmoothModelGrope4D b_link (a + 1)`), its embedded
  meridian cap hitting the `basisB` collar in a unique transverse point, and `M`-fold strictly
  pairwise-disjoint parallel copies `puncturedSphereLikeGrope_parallelCopies` via `subGrope`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop Poincare4DModern.Outer Poincare4DModern.Decomposition
open scoped Topology unitInterval Manifold ContDiff BigOperators

/-! ## Section 1 — Normal-Fiber Reflection (`flipV`) on Caps, Stages & Gropes -/

section NormalFiberFlipV

/-- Reflection `(v₀, v₁) ↦ (v₀, -v₁)` on `Euc2`. -/
def flipV2 (v : Euc2) : Euc2 :=
  WithLp.toLp 2 ![v 0, -(v 1)]

lemma flipV2_invol (v : Euc2) : flipV2 (flipV2 v) = v := by
  ext i; fin_cases i <;> simp [flipV2]

lemma norm_flipV2 (v : Euc2) : ‖flipV2 v‖ = ‖v‖ := by
  have hsq : ‖flipV2 v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [euc2_norm_sq_expand, euc2_norm_sq_expand]
    simp [flipV2]
  nlinarith [norm_nonneg (flipV2 v), norm_nonneg v]

lemma flipV2_zero : flipV2 (0 : Euc2) = 0 := by
  ext i; fin_cases i <;> simp [flipV2]

/-- Continuous linear map version of `flipV2`. -/
def flipV2CLM : Euc2 →L[ℝ] Euc2 where
  toFun := flipV2
  map_add' x y := by ext i; fin_cases i <;> simp [flipV2]; ring
  map_smul' r x := by ext i; fin_cases i <;> simp [flipV2]
  cont := by
    have hpi : Continuous (fun v : Euc2 => fun i : Fin 2 => ![v 0, -(v 1)] i) :=
      continuous_pi fun i => by
        fin_cases i
        · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous
        · exact ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous).neg
    exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp hpi

lemma contDiff_flipV2 : ContDiff ℝ ∞ flipV2 := flipV2CLM.contDiff

lemma flipV2_rotAngle2D_base (t : ℝ) :
    flipV2 (rotAngle2D t torusBaseE0) = rotAngle2D (-t) torusBaseE0 := by
  rw [rotAngle2D_torusBaseE0, rotAngle2D_torusBaseE0]
  ext i; fin_cases i <;> simp [flipV2, Real.cos_neg, Real.sin_neg]

lemma flipV2_rotAngle2D_anti (t : ℝ) :
    flipV2 (rotAngle2D t torusAntiE0) = rotAngle2D (-t) torusAntiE0 := by
  rw [rotAngle2D_torusAntiE0, rotAngle2D_torusAntiE0]
  ext i; fin_cases i <;> simp [flipV2, Real.cos_neg, Real.sin_neg]

/-- 4D fiber reflection `(u, v) ↦ (u, flipV2 v)`. -/
def flipV4 (z : Euc4) : Euc4 :=
  euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, flipV2 (euc4ToEuc2Prod z).2)

lemma flipV4_invol (z : Euc4) : flipV4 (flipV4 z) = z := by
  dsimp only [flipV4]
  rw [euc4ToEuc2Prod_euc2ProdToEuc4, flipV2_invol, euc2ProdToEuc4_euc4ToEuc2Prod]

/-- Continuous linear map version of `flipV4`. -/
def flipV4CLM : Euc4 →L[ℝ] Euc4 :=
  euc2ProdToEuc4CLM.comp (euc4FstCLM.prod (flipV2CLM.comp euc4SndCLM))

lemma flipV4CLM_apply (z : Euc4) : flipV4CLM z = flipV4 z := rfl

lemma contDiff_flipV4 : ContDiff ℝ ∞ flipV4 := flipV4CLM.contDiff

lemma flipV4_bijective_fderiv (z : Euc4) : Function.Bijective (fderiv ℝ flipV4 z) := by
  have h1 : DifferentiableAt ℝ flipV4 z := (contDiff_flipV4.differentiable (by simp)) z
  have h2 : DifferentiableAt ℝ flipV4 (flipV4 z) := (contDiff_flipV4.differentiable (by simp)) (flipV4 z)
  have hcomp : fderiv ℝ flipV4 (flipV4 z) ∘L fderiv ℝ flipV4 z = ContinuousLinearMap.id ℝ Euc4 := by
    rw [← fderiv_comp z h2 h1]
    have hId : (flipV4 ∘ flipV4) = id := funext flipV4_invol
    rw [hId, fderiv_id]
  have hinj : Function.Injective (fderiv ℝ flipV4 z) := fun u v huv => by
    have hu := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L u) hcomp
    have hv := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L v) hcomp
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at hu hv
    rw [← hu, huv, hv]
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩

/-- Fiber-flip map on `attachingRegion`, matching `p_flip` in `modelLinkingAnnulus4D_neg_end`. -/
def flipVAttachingCoord (p : attachingRegion) : attachingRegion :=
  ⟨(p.1.1, ⟨flipV2 p.1.2.1, by rw [mem_closedBall_zero_iff, norm_flipV2]; exact mem_closedBall_zero_iff.mp p.1.2.2⟩),
    p.2⟩

lemma flipVAttachingCoord_invol (p : attachingRegion) :
    flipVAttachingCoord (flipVAttachingCoord p) = p := by
  apply Subtype.ext; apply Prod.ext
  · rfl
  · apply Subtype.ext; exact flipV2_invol p.1.2.1

lemma flipVAttachingCoord_handleToEuc4 (p : attachingRegion) :
    handleToEuc4 (flipVAttachingCoord p).1 = flipV4 (handleToEuc4 p.1) := by
  simp [flipVAttachingCoord, flipV4, handleToEuc4]

lemma isEmbedding_flipVAttachingCoord : Topology.IsEmbedding flipVAttachingCoord := by
  have hcont : Continuous flipVAttachingCoord := by
    refine Continuous.subtype_mk ?_ _
    refine (continuous_fst.comp continuous_subtype_val).prodMk ?_
    exact (contDiff_flipV2.continuous.comp
      (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val))).subtype_mk _
  have : CompactSpace attachingRegion := by
    have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
    have hcl : IsClosed attachingRegion :=
      (isCompact_sphere (0 : Euc2) 1).isClosed.preimage (continuous_subtype_val.comp continuous_fst)
    exact isCompact_iff_compactSpace.mp hcl.isCompact
  exact (hcont.isClosedEmbedding (Function.LeftInverse.injective flipVAttachingCoord_invol)).isEmbedding

/-- Fiber-reflected attaching boundary `b.flipV`. -/
def FramedDiskBoundary.flipV
    {M : Type} [MetricSpace M] {K : Set M} (b : FramedDiskBoundary M K) :
    FramedDiskBoundary M K where
  map := b.map ∘ flipVAttachingCoord
  isEmbedding := b.isEmbedding.comp isEmbedding_flipVAttachingCoord
  disjoint_obstacle := by
    rw [Set.range_comp]
    exact b.disjoint_obstacle.mono_left (Set.image_subset_range _ _)

lemma FramedDiskBoundary.range_flipV
    {M : Type} [MetricSpace M] {K : Set M} (b : FramedDiskBoundary M K) :
    Set.range b.flipV.map = Set.range b.map := by
  ext y; constructor
  · rintro ⟨p, rfl⟩; exact ⟨flipVAttachingCoord p, rfl⟩
  · rintro ⟨p, rfl⟩; exact ⟨flipVAttachingCoord p, by simp [FramedDiskBoundary.flipV, flipVAttachingCoord_invol]⟩

/-- Fiber-reflected `SmoothCap4D`. -/
def SmoothCap4D.flipV
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K} (C : SmoothCap4D b) :
    SmoothCap4D b.flipV := by
  let fH : StandardHandle → StandardHandle := fun p =>
    (p.1, ⟨flipV2 p.2.1, by rw [mem_closedBall_zero_iff, norm_flipV2]; exact mem_closedBall_zero_iff.mp p.2.2⟩)
  have hfH_cont : Continuous fH :=
    continuous_fst.prodMk
      ((contDiff_flipV2.continuous.comp (continuous_subtype_val.comp continuous_snd)).subtype_mk fun p => by
        dsimp only [Function.comp_apply]
        rw [mem_closedBall_zero_iff, norm_flipV2]; exact mem_closedBall_zero_iff.mp p.2.2)
  have hfH_inj : Function.Injective fH := fun p₁ p₂ h => by
    have h1 : p₁.1 = p₂.1 := by simpa [fH] using congrArg Prod.fst h
    have h2 : flipV2 p₁.2.1 = flipV2 p₂.2.1 := by simpa [fH] using congrArg (fun q : StandardHandle => (q.2 : Euc2)) h
    have hv : p₁.2 = p₂.2 := Subtype.ext (by
      have := congrArg flipV2 h2; rwa [flipV2_invol, flipV2_invol] at this)
    exact Prod.ext h1 hv
  exact
    { disc :=
        { framing := C.disc.framing.comp ⟨fH, hfH_cont⟩
          agrees_boundary := fun p => by
            change C.disc.framing (fH p.1) = b.map (flipVAttachingCoord p)
            exact C.disc.agrees_boundary (flipVAttachingCoord p)
          disjoint_K := by
            have hsub : Set.range (C.disc.framing.comp ⟨fH, hfH_cont⟩) ⊆ Set.range C.disc.framing := by
              rintro _ ⟨p, rfl⟩; exact ⟨fH p, rfl⟩
            exact C.disc.disjoint_K.mono_left hsub
          locally_injective := fun p => by
            obtain ⟨U, hU, hinj⟩ := C.disc.locally_injective (fH p)
            exact ⟨fH ⁻¹' U, hfH_cont.continuousAt.preimage_mem_nhds hU,
              fun x hx y hy hxy => hfH_inj (hinj hx hy hxy)⟩
          extMap := C.disc.extMap ∘ flipV4
          contMDiff_extMap := C.disc.contMDiff_extMap.comp contDiff_flipV4.contMDiff
          extMap_eq := fun p => by
            change C.disc.extMap (flipV4 (handleToEuc4 p)) = C.disc.framing (fH p)
            have hEq : flipV4 (handleToEuc4 p) = handleToEuc4 (fH p) := by
              simp [flipV4, handleToEuc4, fH]
            rw [hEq, C.disc.extMap_eq (fH p)] }
      bij_fderiv := fun p => by
        let p' : StandardHandle := fH p
        have hEq : flipV4 (handleToEuc4 p) = handleToEuc4 p' := by simp [flipV4, handleToEuc4, p', fH]
        have h1 : DifferentiableAt ℝ (chartAt Euc4 (C.disc.extMap (handleToEuc4 p')) ∘ C.disc.extMap) (handleToEuc4 p') := by
          have hcd := C.disc.contMDiff_extMap (handleToEuc4 p')
          have hch := (contMDiffAt_iff.mp hcd).2
          simpa [modelWithCornersSelf_coe, Function.comp_def] using
            (hch.differentiableWithinAt (by simp)).differentiableAt (by simp [modelWithCornersSelf_coe])
        have h2 : DifferentiableAt ℝ flipV4 (handleToEuc4 p) := (contDiff_flipV4.differentiable (by simp)) _
        change Function.Bijective (fderiv ℝ ((chartAt Euc4 (C.disc.extMap (flipV4 (handleToEuc4 p))) ∘ C.disc.extMap) ∘ flipV4) (handleToEuc4 p))
        rw [hEq, fderiv_comp (handleToEuc4 p) (by rwa [hEq]) h2, hEq]
        exact (C.bij_fderiv p').comp (flipV4_bijective_fderiv (handleToEuc4 p))
      open_disj_bdy := by
        rw [FramedDiskBoundary.range_flipV]
        refine C.open_disj_bdy.mono_left ?_
        rintro _ ⟨p, hp, rfl⟩
        exact ⟨fH p, hp, rfl⟩ }

lemma SmoothCap4D.flipV_range_eq
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K} (C : SmoothCap4D b) :
    Set.range C.flipV.disc.framing = Set.range C.disc.framing := by
  ext y; constructor
  · rintro ⟨p, rfl⟩
    exact ⟨(p.1, ⟨flipV2 p.2.1, by rw [mem_closedBall_zero_iff, norm_flipV2]; exact mem_closedBall_zero_iff.mp p.2.2⟩),
      by dsimp [SmoothCap4D.flipV]⟩
  · rintro ⟨p, rfl⟩
    refine ⟨(p.1, ⟨flipV2 p.2.1, by rw [mem_closedBall_zero_iff, norm_flipV2]; exact mem_closedBall_zero_iff.mp p.2.2⟩), ?_⟩
    dsimp [SmoothCap4D.flipV]
    congr 1; apply Prod.ext; · rfl
    exact Subtype.ext (flipV2_invol p.2.1)

lemma SmoothCap4D.flipV_open_eq
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K} (C : SmoothCap4D b) :
    C.flipV.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} =
      C.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} := by
  ext y; constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨(p.1, ⟨flipV2 p.2.1, by rw [mem_closedBall_zero_iff, norm_flipV2]; exact mem_closedBall_zero_iff.mp p.2.2⟩),
      hp, by dsimp [SmoothCap4D.flipV]⟩
  · rintro ⟨p, hp, rfl⟩
    refine ⟨(p.1, ⟨flipV2 p.2.1, by rw [mem_closedBall_zero_iff, norm_flipV2]; exact mem_closedBall_zero_iff.mp p.2.2⟩), hp, ?_⟩
    dsimp [SmoothCap4D.flipV]
    congr 1; apply Prod.ext; · rfl
    exact Subtype.ext (flipV2_invol p.2.1)

/-- Radial `φ`-fiber reflection `invPhiRad4D (u, w) = (u, ((2 - ‖w‖) / ‖w‖) • w)` on `torusThickOpenDom`:
sends `torusThickMap θ φ v` identically to `torusThickMap θ φ (flipV2 v)`! -/
def invPhiRad4D (z : Euc4) : Euc4 :=
  let u := (euc4ToEuc2Prod z).1
  let w := (euc4ToEuc2Prod z).2
  euc2ProdToEuc4 (u, ((2 - ‖w‖) * ‖w‖⁻¹) • w)

lemma invPhiRad4D_maps_openDom {z : Euc4} (hz : z ∈ torusThickOpenDom) :
    invPhiRad4D z ∈ torusThickOpenDom := by
  have hw0 : 0 < ‖(euc4ToEuc2Prod z).2‖ := by linarith [hz.2.2.1]
  have h2m : 0 < 2 - ‖(euc4ToEuc2Prod z).2‖ := by linarith [hz.2.2.2]
  have hn1 : ‖(euc4ToEuc2Prod (invPhiRad4D z)).1‖ = ‖(euc4ToEuc2Prod z).1‖ := by
    simp [invPhiRad4D, euc4ToEuc2Prod_euc2ProdToEuc4]
  have hn2 : ‖(euc4ToEuc2Prod (invPhiRad4D z)).2‖ = 2 - ‖(euc4ToEuc2Prod z).2‖ := by
    simp only [invPhiRad4D, euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_eq_abs, abs_mul, abs_inv,
      abs_of_pos h2m, abs_of_pos hw0]
    rw [mul_assoc, inv_mul_cancel₀ hw0.ne', mul_one]
  exact ⟨by linarith [hz.1], by linarith [hz.2.1], by linarith [hz.2.2.2], by linarith [hz.2.2.1]⟩

lemma invPhiRad4D_invol {z : Euc4} (hz : z ∈ torusThickOpenDom) :
    invPhiRad4D (invPhiRad4D z) = z := by
  have hw0 : 0 < ‖(euc4ToEuc2Prod z).2‖ := by linarith [hz.2.2.1]
  have h2m : 0 < 2 - ‖(euc4ToEuc2Prod z).2‖ := by linarith [hz.2.2.2]
  have hn2 : ‖(euc4ToEuc2Prod (invPhiRad4D z)).2‖ = 2 - ‖(euc4ToEuc2Prod z).2‖ := by
    simp only [invPhiRad4D, euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_eq_abs, abs_mul, abs_inv,
      abs_of_pos h2m, abs_of_pos hw0]
    rw [mul_assoc, inv_mul_cancel₀ hw0.ne', mul_one]
  dsimp only [invPhiRad4D]
  rw [euc4ToEuc2Prod_euc2ProdToEuc4]
  have hn2' : ‖(((2 - ‖(euc4ToEuc2Prod z).2‖) * ‖(euc4ToEuc2Prod z).2‖⁻¹) • (euc4ToEuc2Prod z).2)‖ =
      2 - ‖(euc4ToEuc2Prod z).2‖ := by
    simpa [invPhiRad4D, euc4ToEuc2Prod_euc2ProdToEuc4] using hn2
  rw [hn2', smul_smul]
  have hc : (2 - (2 - ‖(euc4ToEuc2Prod z).2‖)) * (2 - ‖(euc4ToEuc2Prod z).2‖)⁻¹ *
      ((2 - ‖(euc4ToEuc2Prod z).2‖) * ‖(euc4ToEuc2Prod z).2‖⁻¹) = 1 := by
    field_simp [hw0.ne', h2m.ne']; ring
  rw [hc, one_smul, euc2ProdToEuc4_euc4ToEuc2Prod]

lemma contDiffOn_invPhiRad4D : ContDiffOn ℝ ∞ invPhiRad4D torusThickOpenDom := by
  have hnorm : ContDiffOn ℝ ∞ (fun z : Euc4 => ‖(euc4ToEuc2Prod z).2‖) torusThickOpenDom := fun z hz =>
    ((contDiffAt_norm ℝ (norm_ne_zero_iff.mp (by change ‖(euc4ToEuc2Prod z).2‖ ≠ 0; linarith [hz.2.2.1]))).comp z
      euc4SndCLM.contDiff.contDiffAt).contDiffWithinAt
  exact euc2ProdToEuc4CLM.contDiff.comp_contDiffOn
    (euc4FstCLM.contDiff.contDiffOn.prodMk
      ((((contDiffOn_const.sub hnorm).mul (hnorm.inv fun z hz => by linarith [hz.2.2.1])).smul
        euc4SndCLM.contDiff.contDiffOn)))

lemma invPhiRad4D_bijective_fderiv {z : Euc4} (hz : z ∈ torusThickOpenDom) :
    Function.Bijective (fderiv ℝ invPhiRad4D z) := by
  have h1 : DifferentiableAt ℝ invPhiRad4D z :=
    (contDiffOn_invPhiRad4D.contDiffAt (isOpen_torusThickOpenDom.mem_nhds hz)).differentiableAt (by simp)
  have h2 : DifferentiableAt ℝ invPhiRad4D (invPhiRad4D z) :=
    (contDiffOn_invPhiRad4D.contDiffAt (isOpen_torusThickOpenDom.mem_nhds (invPhiRad4D_maps_openDom hz))).differentiableAt (by simp)
  have hcomp : fderiv ℝ invPhiRad4D (invPhiRad4D z) ∘L fderiv ℝ invPhiRad4D z =
      ContinuousLinearMap.id ℝ Euc4 := by
    rw [← fderiv_comp z h2 h1]
    have hev : (invPhiRad4D ∘ invPhiRad4D) =ᶠ[𝓝 z] id :=
      Filter.eventually_of_mem (isOpen_torusThickOpenDom.mem_nhds hz) fun y hy => invPhiRad4D_invol hy
    rw [hev.fderiv_eq, fderiv_id]
  have hinj : Function.Injective (fderiv ℝ invPhiRad4D z) := fun u v huv => by
    have hu := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L u) hcomp
    have hv := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L v) hcomp
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at hu hv
    rw [← hu, huv, hv]
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩

lemma invPhiRad4D_torusThickMap {θ φ v : Euc2} (hφ : ‖φ‖ = 1) (hv : ‖v‖ ≤ 1) :
    invPhiRad4D (torusThickMap θ φ v) = torusThickMap θ φ (flipV2 v) := by
  have hv1 : |v 1| ≤ 1 := by
    simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le v (1 : Fin 2)).trans hv
  have hc_pos : 0 < 1 + (1 / 4 : ℝ) * v 1 := by linarith [(abs_le.mp hv1).1]
  have hnorm : ‖(1 + (1 / 4 : ℝ) * v 1) • φ‖ = 1 + (1 / 4 : ℝ) * v 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc_pos, hφ, mul_one]
  unfold invPhiRad4D torusThickMap
  dsimp only
  rw [euc4ToEuc2Prod_euc2ProdToEuc4]
  dsimp only
  rw [hnorm, smul_smul]
  apply congrArg euc2ProdToEuc4
  refine Prod.ext (by simp [flipV2]) ?_
  have hscal : ((2 - (1 + (1 / 4 : ℝ) * v 1)) * (1 + (1 / 4 : ℝ) * v 1)⁻¹) * (1 + (1 / 4 : ℝ) * v 1) =
      1 + (1 / 4 : ℝ) * flipV2 v 1 := by
    have h1 : flipV2 v 1 = -(v 1) := by simp [flipV2]
    rw [h1, mul_assoc, inv_mul_cancel₀ hc_pos.ne', mul_one]; ring
  exact congrArg (· • φ) hscal

lemma invPhiRad4D_torusBasisAMap (p : attachingRegion) :
    invPhiRad4D (torusBasisAMap p) = torusBasisAMap (flipVAttachingCoord p) := by
  unfold torusBasisAMap
  rw [invPhiRad4D_torusThickMap (by rw [norm_rotAngle2D, norm_torusAntiE0])
    (by rw [norm_rotAngle2D, norm_torusBaseE0])]
  rw [flipV2_rotAngle2D_base]
  simp [flipVAttachingCoord, flipV2]

lemma invPhiRad4D_torusBasisBMap (p : attachingRegion) :
    invPhiRad4D (torusBasisBMap p) = torusBasisBMap (flipVAttachingCoord p) := by
  unfold torusBasisBMap
  rw [invPhiRad4D_torusThickMap (mem_sphere_zero_iff_norm.mp p.2)
    (by rw [norm_rotAngle2D, norm_torusAntiE0])]
  rw [flipV2_rotAngle2D_anti]
  simp [flipVAttachingCoord, flipV2]

lemma invPhiRad4D_image_modelPuncturedTorus4D :
    invPhiRad4D '' modelPuncturedTorus4D = modelPuncturedTorus4D := by
  ext y; constructor
  · rintro ⟨_, ⟨⟨⟨θ, φ⟩, v⟩, ⟨h1, -⟩, rfl⟩, rfl⟩
    rw [invPhiRad4D_torusThickMap (mem_sphere_zero_iff_norm.mp φ.2) (mem_closedBall_zero_iff.mp v.2)]
    exact ⟨((θ, φ), ⟨flipV2 v.1, by rw [mem_closedBall_zero_iff, norm_flipV2]; exact mem_closedBall_zero_iff.mp v.2⟩),
      ⟨h1, trivial⟩, rfl⟩
  · rintro ⟨⟨⟨θ, φ⟩, v⟩, ⟨h1, -⟩, rfl⟩
    let v' : ClosedD2 := ⟨flipV2 v.1, by rw [mem_closedBall_zero_iff, norm_flipV2]; exact mem_closedBall_zero_iff.mp v.2⟩
    refine ⟨torusThickMap θ.1 φ.1 v'.1, ⟨((θ, φ), v'), ⟨h1, trivial⟩, rfl⟩, ?_⟩
    rw [invPhiRad4D_torusThickMap (mem_sphere_zero_iff_norm.mp φ.2) (mem_closedBall_zero_iff.mp v'.2)]
    simp [v', flipV2_invol]

lemma invPhiRad4D_image_modelPuncturedTorus4DInt :
    invPhiRad4D '' modelPuncturedTorus4DInt = modelPuncturedTorus4DInt := by
  ext y; constructor
  · rintro ⟨_, ⟨⟨⟨θ, φ⟩, v⟩, ⟨h1, hv⟩, rfl⟩, rfl⟩
    rw [invPhiRad4D_torusThickMap (mem_sphere_zero_iff_norm.mp φ.2) (mem_closedBall_zero_iff.mp v.2)]
    let v' : ClosedD2 := ⟨flipV2 v.1, by rw [mem_closedBall_zero_iff, norm_flipV2]; exact mem_closedBall_zero_iff.mp v.2⟩
    refine ⟨((θ, φ), v'), ⟨h1, ?_⟩, rfl⟩
    change flipV2 v.1 ∈ OpenD2
    rw [OpenD2, Metric.mem_ball, dist_zero_right, norm_flipV2]
    exact mem_ball_zero_iff.mp hv
  · rintro ⟨⟨⟨θ, φ⟩, v⟩, ⟨h1, hv⟩, rfl⟩
    let v' : ClosedD2 := ⟨flipV2 v.1, by rw [mem_closedBall_zero_iff, norm_flipV2]; exact mem_closedBall_zero_iff.mp v.2⟩
    refine ⟨torusThickMap θ.1 φ.1 v'.1, ⟨((θ, φ), v'), ⟨h1, ?_⟩, rfl⟩, ?_⟩
    · change flipV2 v.1 ∈ OpenD2
      rw [OpenD2, Metric.mem_ball, dist_zero_right, norm_flipV2]
      exact mem_ball_zero_iff.mp hv
    · rw [invPhiRad4D_torusThickMap (mem_sphere_zero_iff_norm.mp φ.2) (mem_closedBall_zero_iff.mp v'.2)]
      simp [v', flipV2_invol]

lemma invPhiRad4D_image_modelPuncturedTorusCore :
    invPhiRad4D '' modelPuncturedTorusCore = modelPuncturedTorusCore := by
  ext y; constructor
  · rintro ⟨_, ⟨⟨θ, φ⟩, h1, rfl⟩, rfl⟩
    rw [invPhiRad4D_torusThickMap (mem_sphere_zero_iff_norm.mp φ.2) (by simp), flipV2_zero]
    exact ⟨(θ, φ), h1, rfl⟩
  · rintro ⟨⟨θ, φ⟩, h1, rfl⟩
    refine ⟨torusThickMap θ.1 φ.1 0, ⟨(θ, φ), h1, rfl⟩, ?_⟩
    rw [invPhiRad4D_torusThickMap (mem_sphere_zero_iff_norm.mp φ.2) (by simp), flipV2_zero]

/-- Fiber-reflected `SmoothModelSurfaceStage4D`: keeps identical `thickening`, `intSet`, and `coreSurface`,
and flips `b`, `basisA j`, `basisB j` via `.flipV`! -/
def SmoothModelSurfaceStage4D.flipV
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K} (S : SmoothModelSurfaceStage4D b) :
    SmoothModelSurfaceStage4D b.flipV := by
  let T' : ThickenedSurface4D b.flipV :=
    { genus := S.toThickened.genus
      thickening := S.toThickened.thickening
      isCompact_thickening := S.toThickened.isCompact_thickening
      disjoint_K := S.toThickened.disjoint_K
      bdry_subset := by rw [FramedDiskBoundary.range_flipV]; exact S.toThickened.bdry_subset
      intSet := S.toThickened.intSet
      isOpen_intSet := S.toThickened.isOpen_intSet
      intSet_subset := S.toThickened.intSet_subset
      coreSurface := S.toThickened.coreSurface
      isCompact_coreSurface := S.toThickened.isCompact_coreSurface
      coreSurface_subset := S.toThickened.coreSurface_subset
      isSmooth2DTrace_core := S.toThickened.isSmooth2DTrace_core
      core_bdry_subset := by
        rintro _ ⟨x, -, rfl⟩
        have hfl : flipVAttachingCoord ⟨(boundaryS1ToD2 x, ⟨0, mem_closedBall_self zero_le_one⟩), x.2⟩ =
            ⟨(boundaryS1ToD2 x, ⟨0, mem_closedBall_self zero_le_one⟩), x.2⟩ := by
          apply Subtype.ext; apply Prod.ext; · rfl
          exact Subtype.ext flipV2_zero
        change b.map (flipVAttachingCoord ⟨(boundaryS1ToD2 x, ⟨0, mem_closedBall_self zero_le_one⟩), x.2⟩) ∈ _
        rw [hfl]; exact S.toThickened.core_bdry_subset ⟨x, mem_univ _, rfl⟩
      basisA := fun j => (S.toThickened.basisA j).flipV
      basisB := fun j => (S.toThickened.basisB j).flipV
      basisA_subset := fun j => by rw [FramedDiskBoundary.range_flipV]; exact S.toThickened.basisA_subset j
      basisB_subset := fun j => by rw [FramedDiskBoundary.range_flipV]; exact S.toThickened.basisB_subset j
      basis_pairwiseDisjoint := fun x y hxy => by
        have h := S.toThickened.basis_pairwiseDisjoint hxy
        cases x <;> cases y <;> simpa [FramedDiskBoundary.range_flipV] using h }
  have hflip_img_punc : flipV4 '' (handleToEuc4 '' puncturedDiscBase S.toThickened.genus S.genus_pos) =
      handleToEuc4 '' puncturedDiscBase S.toThickened.genus S.genus_pos := by
    ext z; constructor
    · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
      exact ⟨(p.1, ⟨flipV2 p.2.1, by rw [mem_closedBall_zero_iff, norm_flipV2]; exact mem_closedBall_zero_iff.mp p.2.2⟩),
        hp, by simp [flipV4, handleToEuc4]⟩
    · rintro ⟨p, hp, rfl⟩
      let p' : StandardHandle :=
        (p.1, ⟨flipV2 p.2.1, by rw [mem_closedBall_zero_iff, norm_flipV2]; exact mem_closedBall_zero_iff.mp p.2.2⟩)
      refine ⟨handleToEuc4 p', ⟨p', hp, rfl⟩, ?_⟩
      simp [p', flipV4, handleToEuc4, flipV2_invol]
  have hflip_img_seam : ∀ j : Fin S.toThickened.genus,
      flipV4 '' (handleToEuc4 '' punctureSeam S.toThickened.genus j) =
        handleToEuc4 '' punctureSeam S.toThickened.genus j := fun j => by
    ext z; constructor
    · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
      exact ⟨(p.1, ⟨flipV2 p.2.1, by rw [mem_closedBall_zero_iff, norm_flipV2]; exact mem_closedBall_zero_iff.mp p.2.2⟩),
        hp, by simp [flipV4, handleToEuc4]⟩
    · rintro ⟨p, hp, rfl⟩
      let p' : StandardHandle :=
        (p.1, ⟨flipV2 p.2.1, by rw [mem_closedBall_zero_iff, norm_flipV2]; exact mem_closedBall_zero_iff.mp p.2.2⟩)
      refine ⟨handleToEuc4 p', ⟨p', hp, rfl⟩, ?_⟩
      simp [p', flipV4, handleToEuc4, flipV2_invol]
  exact
    { toThickened := T'
      genus_pos := S.genus_pos
      baseMap := S.baseMap ∘ flipV4
      baseOpenDom := flipV4 ⁻¹' S.baseOpenDom
      isOpen_baseOpenDom := S.isOpen_baseOpenDom.preimage contDiff_flipV4.continuous
      contMDiffOn_baseMap := S.contMDiffOn_baseMap.comp contDiff_flipV4.contMDiff.contMDiffOn fun _ hz => hz
      bij_fderiv_baseMap := fun x hx => by
        have h1 : DifferentiableAt ℝ (chartAt Euc4 (S.baseMap (flipV4 x)) ∘ S.baseMap) (flipV4 x) := by
          have hcd := S.contMDiffOn_baseMap.contMDiffAt (S.isOpen_baseOpenDom.mem_nhds hx)
          have hch := (contMDiffAt_iff.mp hcd).2
          simpa [modelWithCornersSelf_coe, Function.comp_def] using
            (hch.differentiableWithinAt (by simp)).differentiableAt (by simp [modelWithCornersSelf_coe])
        have h2 : DifferentiableAt ℝ flipV4 x := (contDiff_flipV4.differentiable (by simp)) x
        change Function.Bijective (fderiv ℝ ((chartAt Euc4 (S.baseMap (flipV4 x)) ∘ S.baseMap) ∘ flipV4) x)
        rw [fderiv_comp x h1 h2]
        exact (S.bij_fderiv_baseMap (flipV4 x) hx).comp (flipV4_bijective_fderiv x)
      base_subset_dom := fun z hz => S.base_subset_dom (hflip_img_punc ▸ ⟨z, hz, rfl⟩)
      injOn_base := fun z₁ hz₁ z₂ hz₂ hEq => by
        have h := S.injOn_base (hflip_img_punc ▸ ⟨z₁, hz₁, rfl⟩) (hflip_img_punc ▸ ⟨z₂, hz₂, rfl⟩) hEq
        have := congrArg flipV4 h; rwa [flipV4_invol, flipV4_invol] at this
      agrees_b := fun p => by
        change S.baseMap (flipV4 (handleToEuc4 p.1)) = b.map (flipVAttachingCoord p)
        rw [← flipVAttachingCoord_handleToEuc4 p, S.agrees_b (flipVAttachingCoord p)]
      torusMap := fun j => S.torusMap j ∘ invPhiRad4D
      torusOpenDom := fun j => torusThickOpenDom ∩ invPhiRad4D ⁻¹' (S.torusOpenDom j ∩ torusThickOpenDom)
      isOpen_torusOpenDom := fun j =>
        contDiffOn_invPhiRad4D.continuousOn.isOpen_inter_preimage isOpen_torusThickOpenDom
          ((S.isOpen_torusOpenDom j).inter isOpen_torusThickOpenDom)
      contMDiffOn_torusMap := fun j =>
        (S.contMDiffOn_torusMap j).comp (contDiffOn_invPhiRad4D.contMDiffOn.mono Set.inter_subset_left)
          fun _ hz => hz.2.1
      bij_fderiv_torusMap := fun j x hx => by
        have h1 : DifferentiableAt ℝ (chartAt Euc4 (S.torusMap j (invPhiRad4D x)) ∘ S.torusMap j) (invPhiRad4D x) := by
          have hcd := (S.contMDiffOn_torusMap j).contMDiffAt ((S.isOpen_torusOpenDom j).mem_nhds hx.2.1)
          have hch := (contMDiffAt_iff.mp hcd).2
          simpa [modelWithCornersSelf_coe, Function.comp_def] using
            (hch.differentiableWithinAt (by simp)).differentiableAt (by simp [modelWithCornersSelf_coe])
        have h2 : DifferentiableAt ℝ invPhiRad4D x :=
          (contDiffOn_invPhiRad4D.contDiffAt (isOpen_torusThickOpenDom.mem_nhds hx.1)).differentiableAt (by simp)
        change Function.Bijective (fderiv ℝ ((chartAt Euc4 (S.torusMap j (invPhiRad4D x)) ∘ S.torusMap j) ∘ invPhiRad4D) x)
        rw [fderiv_comp x h1 h2]
        exact (S.bij_fderiv_torusMap j (invPhiRad4D x) hx.2.1).comp (invPhiRad4D_bijective_fderiv hx.1)
      torus_subset_dom := fun j z hz =>
        ⟨modelPuncturedTorus4D_subset_openDom hz,
          S.torus_subset_dom j (invPhiRad4D_image_modelPuncturedTorus4D ▸ ⟨z, hz, rfl⟩),
          invPhiRad4D_maps_openDom (modelPuncturedTorus4D_subset_openDom hz)⟩
      injOn_torus := fun j z₁ hz₁ z₂ hz₂ hEq => by
        have h := S.injOn_torus j
          (invPhiRad4D_image_modelPuncturedTorus4D ▸ ⟨z₁, hz₁, rfl⟩)
          (invPhiRad4D_image_modelPuncturedTorus4D ▸ ⟨z₂, hz₂, rfl⟩) hEq
        have := congrArg invPhiRad4D h
        rwa [invPhiRad4D_invol (modelPuncturedTorus4D_subset_openDom hz₁),
          invPhiRad4D_invol (modelPuncturedTorus4D_subset_openDom hz₂)] at this
      torus_pw_disjoint := fun j₁ j₂ hne => by
        simpa only [Set.image_comp, invPhiRad4D_image_modelPuncturedTorus4D] using S.torus_pw_disjoint hne
      seamParam := S.seamParam
      seam_glue := fun j p => by
        change S.baseMap (flipV4 (handleToEuc4 (punctureSeamMap S.toThickened.genus S.genus_pos j p))) =
          S.torusMap j (invPhiRad4D _)
        rw [invPhiRad4D_torusThickMap (mem_sphere_zero_iff_norm.mp (S.seamParam j ⟨p.1.1.1, p.2⟩).1.2.2)
          (mem_closedBall_zero_iff.mp p.1.2.2)]
        have hEq : flipV4 (handleToEuc4 (punctureSeamMap S.toThickened.genus S.genus_pos j p)) =
            handleToEuc4 (punctureSeamMap S.toThickened.genus S.genus_pos j (flipVAttachingCoord p)) := by
          simp [flipV4, handleToEuc4, punctureSeamMap, flipVAttachingCoord]
        rw [hEq, S.seam_glue j (flipVAttachingCoord p)]; rfl
      base_inter_torus := fun j => by
        rw [Set.image_comp, Set.image_comp, Set.image_comp, hflip_img_punc,
          invPhiRad4D_image_modelPuncturedTorus4D, hflip_img_seam j]
        exact S.base_inter_torus j
      thickening_eq := by
        change S.toThickened.thickening = ((S.baseMap ∘ flipV4) '' _) ∪ ⋃ j, (S.torusMap j ∘ invPhiRad4D) '' _
        dsimp only [T']
        simp only [Set.image_comp, hflip_img_punc, invPhiRad4D_image_modelPuncturedTorus4D]
        exact S.thickening_eq
      intSet_eq := by
        have h1 : flipV4 '' (handleToEuc4 '' (handleInterior ∩
            {p : StandardHandle | ∀ j : Fin S.toThickened.genus,
              punctureRadius S.toThickened.genus < ‖(p.1 : Euc2) - punctureCenter S.toThickened.genus j‖})) =
            handleToEuc4 '' (handleInterior ∩
              {p : StandardHandle | ∀ j : Fin S.toThickened.genus,
                punctureRadius S.toThickened.genus < ‖(p.1 : Euc2) - punctureCenter S.toThickened.genus j‖}) := by
          ext z; constructor
          · rintro ⟨_, ⟨p, ⟨⟨hp1, hp2⟩, hp3⟩, rfl⟩, rfl⟩
            refine ⟨(p.1, ⟨flipV2 p.2.1, by rw [mem_closedBall_zero_iff, norm_flipV2]; exact mem_closedBall_zero_iff.mp p.2.2⟩),
              ⟨⟨hp1, ?_⟩, hp3⟩, by simp [flipV4, handleToEuc4]⟩
            change flipV2 p.2.1 ∈ OpenD2
            rw [OpenD2, Metric.mem_ball, dist_zero_right, norm_flipV2]; exact mem_ball_zero_iff.mp hp2
          · rintro ⟨p, ⟨⟨hp1, hp2⟩, hp3⟩, rfl⟩
            let v' : ClosedD2 := ⟨flipV2 p.2.1, by rw [mem_closedBall_zero_iff, norm_flipV2]; exact mem_closedBall_zero_iff.mp p.2.2⟩
            refine ⟨handleToEuc4 (p.1, v'), ⟨(p.1, v'), ⟨⟨hp1, ?_⟩, hp3⟩, rfl⟩, by simp [flipV4, handleToEuc4, v', flipV2_invol]⟩
            change flipV2 p.2.1 ∈ OpenD2
            rw [OpenD2, Metric.mem_ball, dist_zero_right, norm_flipV2]; exact mem_ball_zero_iff.mp hp2
        have h2 : ∀ j : Fin S.toThickened.genus,
            flipV4 '' (handleToEuc4 '' (punctureSeam S.toThickened.genus j ∩ {p : StandardHandle | (p.2 : Euc2) ∈ OpenD2})) =
              handleToEuc4 '' (punctureSeam S.toThickened.genus j ∩ {p : StandardHandle | (p.2 : Euc2) ∈ OpenD2}) := fun j => by
          ext z; constructor
          · rintro ⟨_, ⟨p, ⟨hp1, hp2⟩, rfl⟩, rfl⟩
            refine ⟨(p.1, ⟨flipV2 p.2.1, by rw [mem_closedBall_zero_iff, norm_flipV2]; exact mem_closedBall_zero_iff.mp p.2.2⟩),
              ⟨hp1, ?_⟩, by simp [flipV4, handleToEuc4]⟩
            change flipV2 p.2.1 ∈ OpenD2
            rw [OpenD2, Metric.mem_ball, dist_zero_right, norm_flipV2]; exact mem_ball_zero_iff.mp hp2
          · rintro ⟨p, ⟨hp1, hp2⟩, rfl⟩
            let v' : ClosedD2 := ⟨flipV2 p.2.1, by rw [mem_closedBall_zero_iff, norm_flipV2]; exact mem_closedBall_zero_iff.mp p.2.2⟩
            refine ⟨handleToEuc4 (p.1, v'), ⟨(p.1, v'), ⟨hp1, ?_⟩, rfl⟩, by simp [flipV4, handleToEuc4, v', flipV2_invol]⟩
            change flipV2 p.2.1 ∈ OpenD2
            rw [OpenD2, Metric.mem_ball, dist_zero_right, norm_flipV2]; exact mem_ball_zero_iff.mp hp2
        change S.toThickened.intSet = ((S.baseMap ∘ flipV4) '' _) ∪ (⋃ j, (S.torusMap j ∘ invPhiRad4D) '' _) ∪
          (⋃ j, (S.baseMap ∘ flipV4) '' _)
        dsimp only [T']
        simp only [Set.image_comp, h1, h2, invPhiRad4D_image_modelPuncturedTorus4DInt]
        exact S.intSet_eq
      coreSurface_eq := by
        have h1 : flipV4 '' (handleToEuc4 '' (puncturedDiscBase S.toThickened.genus S.genus_pos ∩
            {p : StandardHandle | (p.2 : Euc2) = 0})) =
            handleToEuc4 '' (puncturedDiscBase S.toThickened.genus S.genus_pos ∩
              {p : StandardHandle | (p.2 : Euc2) = 0}) := by
          ext z; constructor
          · rintro ⟨_, ⟨p, ⟨hp1, hp2⟩, rfl⟩, rfl⟩
            have hp2' : (p.2 : Euc2) = 0 := hp2
            refine ⟨p, ⟨hp1, hp2⟩, ?_⟩
            simp [flipV4, handleToEuc4, hp2', flipV2_zero]
          · rintro ⟨p, ⟨hp1, hp2⟩, rfl⟩
            have hp2' : (p.2 : Euc2) = 0 := hp2
            exact ⟨handleToEuc4 p, ⟨p, ⟨hp1, hp2⟩, rfl⟩, by simp [flipV4, handleToEuc4, hp2', flipV2_zero]⟩
        change S.toThickened.coreSurface = ((S.baseMap ∘ flipV4) '' _) ∪ ⋃ j, (S.torusMap j ∘ invPhiRad4D) '' _
        dsimp only [T']
        simp only [Set.image_comp, h1, invPhiRad4D_image_modelPuncturedTorusCore]
        exact S.coreSurface_eq
      basisA_subset_bdry := fun j => by
        change Set.range (S.toThickened.basisA j).flipV.map ⊆ (S.torusMap j ∘ invPhiRad4D) '' _ \ _
        rw [FramedDiskBoundary.range_flipV, Set.image_comp, invPhiRad4D_image_modelPuncturedTorus4D]
        exact S.basisA_subset_bdry j
      basisB_subset_bdry := fun j => by
        change Set.range (S.toThickened.basisB j).flipV.map ⊆ (S.torusMap j ∘ invPhiRad4D) '' _ \ _
        rw [FramedDiskBoundary.range_flipV, Set.image_comp, invPhiRad4D_image_modelPuncturedTorus4D]
        exact S.basisB_subset_bdry j
      basisA_eq := fun j p => by
        change (S.toThickened.basisA j).map (flipVAttachingCoord p) = S.torusMap j (invPhiRad4D (torusBasisAMap p))
        rw [invPhiRad4D_torusBasisAMap, S.basisA_eq j]
      basisB_eq := fun j p => by
        change (S.toThickened.basisB j).map (flipVAttachingCoord p) = S.torusMap j (invPhiRad4D (torusBasisBMap p))
        rw [invPhiRad4D_torusBasisBMap, S.basisB_eq j] }

/-- Recursive fiber reflection `SmoothModelGrope4D.flipV` on ANY height-`h` smooth model grope,
preserving `bodyCarrier`, `capsCarrier`, and `openCapsCarrier` identically! -/
def SmoothModelGrope4D.flipV
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} :
    ∀ {h : ℕ} {b : FramedDiskBoundary M K} (G : SmoothModelGrope4D b h),
      { G' : SmoothModelGrope4D b.flipV h //
        SmoothModelGrope4D.bodyCarrier G' = SmoothModelGrope4D.bodyCarrier G ∧
        SmoothModelGrope4D.capsCarrier G' = SmoothModelGrope4D.capsCarrier G ∧
        SmoothModelGrope4D.openCapsCarrier G' = SmoothModelGrope4D.openCapsCarrier G } := by
  intro h
  induction h with
  | zero =>
    intro b C
    exact ⟨SmoothCap4D.flipV C, b.range_flipV,
      by dsimp only [SmoothModelGrope4D.capsCarrier, smoothModelGropeLevel]; exact SmoothCap4D.flipV_range_eq C,
      by dsimp only [SmoothModelGrope4D.openCapsCarrier, smoothModelGropeLevel]; exact SmoothCap4D.flipV_open_eq C⟩
  | succ h ih =>
    intro b G
    let G0 : SmoothModelGropeStep b (smoothModelGropeLevel K h).Grope (smoothModelGropeLevel K h).Grope
        (fun {b'} => (smoothModelGropeLevel K h).bodyCarrier)
        (fun {b'} => (smoothModelGropeLevel K h).openCapsCarrier)
        (fun {b'} => (smoothModelGropeLevel K h).bodyCarrier)
        (fun {b'} => (smoothModelGropeLevel K h).openCapsCarrier) := G
    let fA := fun j => ih (G0.childA j)
    let fB := fun j => ih (G0.childB j)
    have hfA_body : ∀ j, (smoothModelGropeLevel K h).bodyCarrier (fA j).1 =
        (smoothModelGropeLevel K h).bodyCarrier (G0.childA j) := fun j => (fA j).2.1
    have hfB_body : ∀ j, (smoothModelGropeLevel K h).bodyCarrier (fB j).1 =
        (smoothModelGropeLevel K h).bodyCarrier (G0.childB j) := fun j => (fB j).2.1
    have hfA_caps : ∀ j, (smoothModelGropeLevel K h).capsCarrier (fA j).1 =
        (smoothModelGropeLevel K h).capsCarrier (G0.childA j) := fun j => (fA j).2.2.1
    have hfB_caps : ∀ j, (smoothModelGropeLevel K h).capsCarrier (fB j).1 =
        (smoothModelGropeLevel K h).capsCarrier (G0.childB j) := fun j => (fB j).2.2.1
    have hfA_open : ∀ j, (smoothModelGropeLevel K h).openCapsCarrier (fA j).1 =
        (smoothModelGropeLevel K h).openCapsCarrier (G0.childA j) := fun j => (fA j).2.2.2
    have hfB_open : ∀ j, (smoothModelGropeLevel K h).openCapsCarrier (fB j).1 =
        (smoothModelGropeLevel K h).openCapsCarrier (G0.childB j) := fun j => (fB j).2.2.2
    let G' : SmoothModelGrope4D b.flipV (h + 1) :=
      { stage := G0.stage.flipV
        childA := fun j => (fA j).1
        childB := fun j => (fB j).1
        childA_inter_stage := fun j => by
          change (smoothModelGropeLevel K h).bodyCarrier (fA j).1 ∩ G0.stage.toThickened.thickening =
            Set.range (G0.stage.toThickened.basisA j).flipV.map
          rw [hfA_body j, FramedDiskBoundary.range_flipV]; exact G0.childA_inter_stage j
        childB_inter_stage := fun j => by
          change (smoothModelGropeLevel K h).bodyCarrier (fB j).1 ∩ G0.stage.toThickened.thickening =
            Set.range (G0.stage.toThickened.basisB j).flipV.map
          rw [hfB_body j, FramedDiskBoundary.range_flipV]; exact G0.childB_inter_stage j
        child_body_pw := fun x y hxy => by
          have h0 : Disjoint
              (Sum.elim (fun j => (smoothModelGropeLevel K h).bodyCarrier (G0.childA j))
                (fun j => (smoothModelGropeLevel K h).bodyCarrier (G0.childB j)) x)
              (Sum.elim (fun j => (smoothModelGropeLevel K h).bodyCarrier (G0.childA j))
                (fun j => (smoothModelGropeLevel K h).bodyCarrier (G0.childB j)) y) := G0.child_body_pw hxy
          rcases x with j₁ | j₁ <;> rcases y with j₂ | j₂
          · change Disjoint ((smoothModelGropeLevel K h).bodyCarrier (fA j₁).1)
              ((smoothModelGropeLevel K h).bodyCarrier (fA j₂).1)
            rw [hfA_body j₁, hfA_body j₂]; exact h0
          · change Disjoint ((smoothModelGropeLevel K h).bodyCarrier (fA j₁).1)
              ((smoothModelGropeLevel K h).bodyCarrier (fB j₂).1)
            rw [hfA_body j₁, hfB_body j₂]; exact h0
          · change Disjoint ((smoothModelGropeLevel K h).bodyCarrier (fB j₁).1)
              ((smoothModelGropeLevel K h).bodyCarrier (fA j₂).1)
            rw [hfB_body j₁, hfA_body j₂]; exact h0
          · change Disjoint ((smoothModelGropeLevel K h).bodyCarrier (fB j₁).1)
              ((smoothModelGropeLevel K h).bodyCarrier (fB j₂).1)
            rw [hfB_body j₁, hfB_body j₂]; exact h0
        child_openCaps_disj_body := fun x => by
          have h0 : Disjoint
              (Sum.elim (fun j => (smoothModelGropeLevel K h).openCapsCarrier (G0.childA j))
                (fun j => (smoothModelGropeLevel K h).openCapsCarrier (G0.childB j)) x)
              (G0.stage.toThickened.thickening ∪
                (⋃ j, (smoothModelGropeLevel K h).bodyCarrier (G0.childA j)) ∪
                (⋃ j, (smoothModelGropeLevel K h).bodyCarrier (G0.childB j))) := G0.child_openCaps_disj_body x
          have hB : G0.stage.flipV.toThickened.thickening ∪
              (⋃ j : Fin G0.stage.toThickened.genus, (smoothModelGropeLevel K h).bodyCarrier (fA j).1) ∪
              (⋃ j : Fin G0.stage.toThickened.genus, (smoothModelGropeLevel K h).bodyCarrier (fB j).1) =
              G0.stage.toThickened.thickening ∪
              (⋃ j, (smoothModelGropeLevel K h).bodyCarrier (G0.childA j)) ∪
              (⋃ j, (smoothModelGropeLevel K h).bodyCarrier (G0.childB j)) := by
            simp only [SmoothModelSurfaceStage4D.flipV, hfA_body, hfB_body]
          rcases x with j | j
          · change Disjoint ((smoothModelGropeLevel K h).openCapsCarrier (fA j).1)
              (G0.stage.flipV.toThickened.thickening ∪
                (⋃ j : Fin G0.stage.toThickened.genus, (smoothModelGropeLevel K h).bodyCarrier (fA j).1) ∪
                (⋃ j : Fin G0.stage.toThickened.genus, (smoothModelGropeLevel K h).bodyCarrier (fB j).1))
            rw [hfA_open j, hB]; exact h0
          · change Disjoint ((smoothModelGropeLevel K h).openCapsCarrier (fB j).1)
              (G0.stage.flipV.toThickened.thickening ∪
                (⋃ j : Fin G0.stage.toThickened.genus, (smoothModelGropeLevel K h).bodyCarrier (fA j).1) ∪
                (⋃ j : Fin G0.stage.toThickened.genus, (smoothModelGropeLevel K h).bodyCarrier (fB j).1))
            rw [hfB_open j, hB]; exact h0 }
    exact ⟨G',
      by change G0.stage.flipV.toThickened.thickening ∪
            (⋃ j, (smoothModelGropeLevel K h).bodyCarrier (fA j).1) ∪
            (⋃ j, (smoothModelGropeLevel K h).bodyCarrier (fB j).1) = _
         simp only [SmoothModelSurfaceStage4D.flipV, hfA_body, hfB_body]; rfl,
      by change (⋃ j, (smoothModelGropeLevel K h).capsCarrier (fA j).1) ∪
            (⋃ j, (smoothModelGropeLevel K h).capsCarrier (fB j).1) = _
         simp only [hfA_caps, hfB_caps]; rfl,
      by change (⋃ j, (smoothModelGropeLevel K h).openCapsCarrier (fA j).1) ∪
            (⋃ j, (smoothModelGropeLevel K h).openCapsCarrier (fB j).1) = _
         simp only [hfA_open, hfB_open]; rfl⟩

end NormalFiberFlipV

/-! ## Section 2 — Möbius Disc Automorphisms (`mobiusNeg2D`, `mobiusPos2D`) & Grope Reparametrization -/

section MobiusDiscAutomorphisms

/-- Positive hole center `(-1/5, 0)` of `mobiusPants2D` for radius `3/2` (`‖mobiusPants2D w‖ ≤ 3/2 ↔ ‖w - (-1/5, 0)‖ ≥ 3/10`). -/
def pantsHolePos32 : Euc2 := WithLp.toLp 2 ![-(1 / 5 : ℝ), 0]

lemma mobiusPants2D_norm_le_three_halves_iff {w : Euc2} (hw : w ≠ 0) :
    ‖mobiusPants2D w‖ ≤ 3 / 2 ↔ (3 / 10 : ℝ) ≤ ‖w - pantsHolePos32‖ := by
  have hwn : 0 < ‖w‖ := norm_pos_iff.mpr hw
  have h1 : ‖mobiusPants2D w‖ ≤ 3 / 2 ↔ ‖mobiusPants2D w‖ ^ 2 ≤ 9 / 4 :=
    ⟨fun h => by nlinarith [norm_nonneg (mobiusPants2D w)], fun h => by nlinarith [norm_nonneg (mobiusPants2D w)]⟩
  have h2 : (3 / 10 : ℝ) ≤ ‖w - pantsHolePos32‖ ↔ (9 / 100 : ℝ) ≤ ‖w - pantsHolePos32‖ ^ 2 :=
    ⟨fun h => by nlinarith, fun h => by nlinarith [norm_nonneg (w - pantsHolePos32)]⟩
  rw [h1, h2, euc2_norm_sq_expand, euc2_norm_sq_expand]
  have hwsq : w 0 ^ 2 + w 1 ^ 2 = ‖w‖ ^ 2 := (euc2_norm_sq_expand w).symm
  have hL : (mobiusPants2D w 0) ^ 2 + (mobiusPants2D w 1) ^ 2 =
      1 - w 0 / (2 * ‖w‖ ^ 2) + 1 / (16 * ‖w‖ ^ 2) := by
    simp only [mobiusPants2D, Matrix.cons_val_zero, Matrix.cons_val_one, hwsq]
    have hne : ‖w‖ ≠ 0 := hwn.ne'
    field_simp [hne]; nlinarith [hwsq]
  have hR : ((w - pantsHolePos32) 0) ^ 2 + ((w - pantsHolePos32) 1) ^ 2 =
      ‖w‖ ^ 2 + (2 / 5 : ℝ) * w 0 + 1 / 25 := by
    simp only [PiLp.sub_apply, pantsHolePos32, Matrix.cons_val_zero, Matrix.cons_val_one]
    nlinarith [hwsq]
  rw [hL, hR]
  have hmul : 0 < 16 * ‖w‖ ^ 2 := by positivity
  constructor <;> intro h
  · have h' : (1 - w 0 / (2 * ‖w‖ ^ 2) + 1 / (16 * ‖w‖ ^ 2)) * (16 * ‖w‖ ^ 2) ≤ (9 / 4 : ℝ) * (16 * ‖w‖ ^ 2) :=
      mul_le_mul_of_nonneg_right h hmul.le
    have hne : ‖w‖ ≠ 0 := hwn.ne'
    field_simp [hne] at h'; linarith
  · rw [← mul_le_mul_iff_right₀ hmul]
    have hne : ‖w‖ ≠ 0 := hwn.ne'
    field_simp [hne]; linarith

lemma mobiusPants2D_ne_zero_of_outside_pos32 {w : Euc2} (hw : (1 / 5 : ℝ) < ‖w - pantsHolePos32‖) :
    w ≠ 0 := by
  intro h0; subst h0
  have hn : ‖(0 : Euc2) - pantsHolePos32‖ = 1 / 5 := by
    have hsq : ‖(0 : Euc2) - pantsHolePos32‖ ^ 2 = (1 / 5 : ℝ) ^ 2 := by
      rw [euc2_norm_sq_expand]; simp [pantsHolePos32]
    nlinarith [norm_nonneg ((0 : Euc2) - pantsHolePos32)]
  linarith

/-- Holomorphic Möbius disc involution `u ↦ -(2u + 1)/(u + 2)` matching `mobiusPants2D` on `pantsHoleNeg`. -/
def mobiusNeg2D (u : Euc2) : Euc2 :=
  let d : ℝ := (u 0 + 2) ^ 2 + u 1 ^ 2
  WithLp.toLp 2 ![-((2 * u 0 + 1) * (u 0 + 2) + 2 * u 1 ^ 2) / d, -(3 * u 1) / d]

private lemma mobiusNeg2D_denom_pos {u : Euc2} (hu : ‖u‖ < 3 / 2) :
    0 < (u 0 + 2) ^ 2 + u 1 ^ 2 := by
  have h0 : |u 0| < 3 / 2 := lt_of_le_of_lt (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le u (0 : Fin 2)) hu
  have hpos : 0 < u 0 + 2 := by linarith [(abs_lt.mp h0).1]
  nlinarith [sq_nonneg (u 1)]

lemma mobiusNeg2D_norm_sq {u : Euc2} (hu : ‖u‖ < 3 / 2) :
    ‖mobiusNeg2D u‖ ^ 2 = ((2 * u 0 + 1) ^ 2 + (2 * u 1) ^ 2) / ((u 0 + 2) ^ 2 + u 1 ^ 2) := by
  have hd : 0 < (u 0 + 2) ^ 2 + u 1 ^ 2 := mobiusNeg2D_denom_pos hu
  rw [euc2_norm_sq_expand]
  simp only [mobiusNeg2D, Matrix.cons_val_zero, Matrix.cons_val_one]
  field_simp [hd.ne']; ring

lemma mobiusNeg2D_one_sub_norm_sq {u : Euc2} (hu : ‖u‖ < 3 / 2) :
    1 - ‖mobiusNeg2D u‖ ^ 2 = 3 * (1 - ‖u‖ ^ 2) / ((u 0 + 2) ^ 2 + u 1 ^ 2) := by
  have hd : 0 < (u 0 + 2) ^ 2 + u 1 ^ 2 := mobiusNeg2D_denom_pos hu
  rw [mobiusNeg2D_norm_sq hu, euc2_norm_sq_expand]
  field_simp [hd.ne']; ring

lemma mobiusNeg2D_norm_le_one_iff {u : Euc2} (hu : ‖u‖ < 3 / 2) :
    ‖mobiusNeg2D u‖ ≤ 1 ↔ ‖u‖ ≤ 1 := by
  have hd : 0 < (u 0 + 2) ^ 2 + u 1 ^ 2 := mobiusNeg2D_denom_pos hu
  have h := mobiusNeg2D_one_sub_norm_sq hu
  constructor <;> intro hle
  · have hnn : 0 ≤ 3 * (1 - ‖u‖ ^ 2) / ((u 0 + 2) ^ 2 + u 1 ^ 2) := by
      rw [← h]; nlinarith [norm_nonneg (mobiusNeg2D u)]
    have hnum : 0 ≤ 3 * (1 - ‖u‖ ^ 2) := (div_nonneg_iff.mp hnn).resolve_right (fun hc => by linarith [hc.2]) |>.1
    nlinarith [norm_nonneg u]
  · have hnn : 0 ≤ 1 - ‖mobiusNeg2D u‖ ^ 2 := by
      rw [h]; exact div_nonneg (by nlinarith [norm_nonneg u]) hd.le
    nlinarith [norm_nonneg (mobiusNeg2D u)]

lemma mobiusNeg2D_norm_lt_one_iff {u : Euc2} (hu : ‖u‖ < 3 / 2) :
    ‖mobiusNeg2D u‖ < 1 ↔ ‖u‖ < 1 := by
  have hd : 0 < (u 0 + 2) ^ 2 + u 1 ^ 2 := mobiusNeg2D_denom_pos hu
  have h := mobiusNeg2D_one_sub_norm_sq hu
  constructor <;> intro hlt
  · have hpos : 0 < 3 * (1 - ‖u‖ ^ 2) / ((u 0 + 2) ^ 2 + u 1 ^ 2) := by
      rw [← h]; nlinarith [norm_nonneg (mobiusNeg2D u)]
    have hnum : 0 < 3 * (1 - ‖u‖ ^ 2) := (div_pos_iff.mp hpos).resolve_right (fun hc => by linarith [hc.2]) |>.1
    nlinarith [norm_nonneg u]
  · have hpos : 0 < 1 - ‖mobiusNeg2D u‖ ^ 2 := by
      rw [h]; exact div_pos (by nlinarith [norm_nonneg u]) hd
    nlinarith [norm_nonneg (mobiusNeg2D u)]

lemma mobiusNeg2D_norm_eq_one_of {u : Euc2} (hu : ‖u‖ = 1) : ‖mobiusNeg2D u‖ = 1 := by
  have h := mobiusNeg2D_one_sub_norm_sq (by linarith : ‖u‖ < 3 / 2)
  rw [hu] at h; norm_num at h
  nlinarith [norm_nonneg (mobiusNeg2D u)]

lemma mobiusNeg2D_invol {u : Euc2} (hu : ‖u‖ < 3 / 2) :
    mobiusNeg2D (mobiusNeg2D u) = u := by
  have hd : 0 < (u 0 + 2) ^ 2 + u 1 ^ 2 := mobiusNeg2D_denom_pos hu
  have hd2_eq : (mobiusNeg2D u 0 + 2) ^ 2 + (mobiusNeg2D u 1) ^ 2 = 9 / ((u 0 + 2) ^ 2 + u 1 ^ 2) := by
    simp only [mobiusNeg2D, Matrix.cons_val_zero, Matrix.cons_val_one]
    field_simp [hd.ne']; ring
  have hd2_ne : (mobiusNeg2D u 0 + 2) ^ 2 + (mobiusNeg2D u 1) ^ 2 ≠ 0 := by rw [hd2_eq]; positivity
  ext i; fin_cases i
  · change -((2 * mobiusNeg2D u 0 + 1) * (mobiusNeg2D u 0 + 2) + 2 * (mobiusNeg2D u 1) ^ 2) /
        ((mobiusNeg2D u 0 + 2) ^ 2 + (mobiusNeg2D u 1) ^ 2) = u 0
    rw [hd2_eq]
    simp only [mobiusNeg2D, Matrix.cons_val_zero, Matrix.cons_val_one]
    field_simp [hd.ne']; ring
  · change -(3 * mobiusNeg2D u 1) / ((mobiusNeg2D u 0 + 2) ^ 2 + (mobiusNeg2D u 1) ^ 2) = u 1
    rw [hd2_eq]
    simp only [mobiusNeg2D, Matrix.cons_val_zero, Matrix.cons_val_one]
    field_simp [hd.ne']; ring

lemma contDiffOn_mobiusNeg2D : ContDiffOn ℝ ∞ mobiusNeg2D {u : Euc2 | ‖u‖ < 3 / 2} := by
  let p0 : Euc2 → ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)
  let p1 : Euc2 → ℝ := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)
  let U : Set Euc2 := {u : Euc2 | ‖u‖ < 3 / 2}
  have hp0 : ContDiffOn ℝ ∞ p0 U := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.contDiffOn
  have hp1 : ContDiffOn ℝ ∞ p1 U := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.contDiffOn
  have hd : ContDiffOn ℝ ∞ (fun u => (p0 u + 2) ^ 2 + p1 u ^ 2) U :=
    ((hp0.add contDiffOn_const).pow 2).add (hp1.pow 2)
  have hdnz : ∀ u ∈ U, (p0 u + 2) ^ 2 + p1 u ^ 2 ≠ 0 := fun u hu => (mobiusNeg2D_denom_pos hu).ne'
  have hpi : ContDiffOn ℝ ∞
      (fun u => fun i : Fin 2 => ![-((2 * p0 u + 1) * (p0 u + 2) + 2 * p1 u ^ 2) / ((p0 u + 2) ^ 2 + p1 u ^ 2),
        -(3 * p1 u) / ((p0 u + 2) ^ 2 + p1 u ^ 2)] i) U := by
    refine contDiffOn_pi.mpr fun i => ?_
    fin_cases i
    · exact (((((contDiffOn_const.mul hp0).add contDiffOn_const).mul (hp0.add contDiffOn_const)).add
        (contDiffOn_const.mul (hp1.pow 2))).neg).div hd hdnz
    · exact ((contDiffOn_const.mul hp1).neg).div hd hdnz
  exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp_contDiffOn hpi

private lemma sq_sum_div_identity_neg (P Q x y : ℝ) (hd : x ^ 2 + y ^ 2 ≠ 0) :
    (x ^ 2 + y ^ 2) * ((-(P * x + Q * y) / (x ^ 2 + y ^ 2)) ^ 2 +
      (-(Q * x - P * y) / (x ^ 2 + y ^ 2)) ^ 2) = P ^ 2 + Q ^ 2 := by
  field_simp [hd]; ring

private lemma sq_sum_div_identity_pos (P Q x y : ℝ) (hd : x ^ 2 + y ^ 2 ≠ 0) :
    (x ^ 2 + y ^ 2) * (((P * x + Q * y) / (x ^ 2 + y ^ 2)) ^ 2 +
      ((Q * x - P * y) / (x ^ 2 + y ^ 2)) ^ 2) = P ^ 2 + Q ^ 2 := by
  field_simp [hd]; ring

private lemma quad_complete_sq_neg (A p q k u0 u1 : ℝ) (hA : A ≠ 0) :
    A * ((u0 - -p / A) ^ 2 + (u1 - -q / A) ^ 2 - (k / A) ^ 2) =
      A * (u0 ^ 2 + u1 ^ 2) + 2 * p * u0 + 2 * q * u1 + (p ^ 2 + q ^ 2 - k ^ 2) / A := by
  field_simp [hA]; ring

private lemma quad_complete_sq_pos (A p q k u0 u1 : ℝ) (hA : A ≠ 0) :
    A * ((u0 - -p / A) ^ 2 + (u1 - q / A) ^ 2 - (k / A) ^ 2) =
      A * (u0 ^ 2 + u1 ^ 2) + 2 * p * u0 - 2 * q * u1 + (p ^ 2 + q ^ 2 - k ^ 2) / A := by
  field_simp [hA]; ring

private lemma quad_expand_neg (a0 a1 b0 b1 r u0 u1 : ℝ) :
    (a0 * u0 - a1 * u1 + b0) ^ 2 + (a0 * u1 + a1 * u0 + b1) ^ 2 -
      ((u0 + 2) ^ 2 + u1 ^ 2) * r ^ 2 =
    (a0 ^ 2 + a1 ^ 2 - r ^ 2) * (u0 ^ 2 + u1 ^ 2) +
      2 * (a0 * b0 + a1 * b1 - 2 * r ^ 2) * u0 +
      2 * (a0 * b1 - a1 * b0) * u1 + (b0 ^ 2 + b1 ^ 2 - 4 * r ^ 2) := by
  ring

private lemma quad_expand_pos (a0 a1 b0 b1 r u0 u1 : ℝ) :
    (a0 * u0 + a1 * u1 + b0) ^ 2 + (-(a0 * u1) + a1 * u0 + b1) ^ 2 -
      ((3 - 2 * u0) ^ 2 + 4 * u1 ^ 2) * r ^ 2 =
    (a0 ^ 2 + a1 ^ 2 - 4 * r ^ 2) * (u0 ^ 2 + u1 ^ 2) +
      2 * (a0 * b0 + a1 * b1 + 6 * r ^ 2) * u0 -
      2 * (a0 * b1 - a1 * b0) * u1 + (b0 ^ 2 + b1 ^ 2 - 9 * r ^ 2) := by
  ring

lemma mobiusNeg2D_pants_match {θ : Euc2} (hθ : ‖θ‖ = 1) :
    mobiusPants2D (pantsHoleNeg + (1 / 6 : ℝ) • θ) = (1 / 2 : ℝ) • mobiusNeg2D θ := by
  have hsq : θ 0 ^ 2 + θ 1 ^ 2 = 1 := by rw [← euc2_norm_sq_expand, hθ]; norm_num
  have hd : 0 < (θ 0 + 2) ^ 2 + θ 1 ^ 2 := mobiusNeg2D_denom_pos (by linarith)
  have hd_pants : 4 * ((1 / 3 + (1 / 6 : ℝ) * θ 0) ^ 2 + ((1 / 6 : ℝ) * θ 1) ^ 2) =
      ((θ 0 + 2) ^ 2 + θ 1 ^ 2) / 9 := by ring
  ext i; fin_cases i
  · simp only [Fin.zero_eta, mobiusPants2D, mobiusNeg2D, pantsHoleNeg, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue, zero_add]
    rw [hd_pants]; field_simp [hd.ne']; nlinarith [hsq]
  · simp only [Fin.mk_one, mobiusPants2D, mobiusNeg2D, pantsHoleNeg, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue, zero_add]
    rw [hd_pants]; field_simp [hd.ne']; ring

/-- Exact preimage of any small disc `closedBall c r` (`‖c‖ + r < 1/4`) under `mobiusNeg2D` is a Euclidean disc! -/
lemma mobiusNeg2D_preimage_ball {c : Euc2} {r : ℝ} (hr0 : 0 < r) (hcr : ‖c‖ + r < 1 / 4) :
    ∃ (c' : Euc2) (r' : ℝ), 0 < r' ∧ ‖c'‖ + r' < 1 ∧
      ∀ u : Euc2, ‖u‖ ≤ 1 →
        (‖mobiusNeg2D u - c‖ < r ↔ ‖u - c'‖ < r') ∧
        (‖mobiusNeg2D u - c‖ = r ↔ ‖u - c'‖ = r') := by
  let a0 : ℝ := 2 + c 0; let a1 : ℝ := c 1
  let b0 : ℝ := 1 + 2 * c 0; let b1 : ℝ := 2 * c 1
  let A : ℝ := a0 ^ 2 + a1 ^ 2 - r ^ 2
  have hc0 : |c 0| < 1 / 4 := lt_of_le_of_lt (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le c (0 : Fin 2)) (by linarith)
  have hA_pos : 0 < A := by
    have ha0 : 7 / 4 < a0 := by dsimp [a0]; linarith [(abs_lt.mp hc0).1]
    have hr1 : r < 1 / 4 := by linarith [norm_nonneg c]
    dsimp only [A]; nlinarith [sq_nonneg a1]
  let c' : Euc2 := WithLp.toLp 2 ![-(a0 * b0 + a1 * b1 - 2 * r ^ 2) / A, -(a0 * b1 - a1 * b0) / A]
  let r' : ℝ := 3 * r / A
  have hr'_pos : 0 < r' := div_pos (by linarith) hA_pos
  have hkey : ∀ u : Euc2, ‖u‖ ≤ 1 →
      ((u 0 + 2) ^ 2 + u 1 ^ 2) * (‖mobiusNeg2D u - c‖ ^ 2 - r ^ 2) =
        A * (‖u - c'‖ ^ 2 - r' ^ 2) := fun u hu => by
    have hd : 0 < (u 0 + 2) ^ 2 + u 1 ^ 2 := mobiusNeg2D_denom_pos (by linarith)
    let P : ℝ := a0 * u 0 - a1 * u 1 + b0
    let Q : ℝ := a0 * u 1 + a1 * u 0 + b1
    have hstep1 : ((u 0 + 2) ^ 2 + u 1 ^ 2) * ‖mobiusNeg2D u - c‖ ^ 2 = P ^ 2 + Q ^ 2 := by
      rw [euc2_norm_sq_expand]
      simp only [PiLp.sub_apply, mobiusNeg2D, Matrix.cons_val_zero, Matrix.cons_val_one]
      have hre : -((2 * u 0 + 1) * (u 0 + 2) + 2 * u 1 ^ 2) - c 0 * ((u 0 + 2) ^ 2 + u 1 ^ 2) =
          -(P * (u 0 + 2) + Q * u 1) := by dsimp only [P, Q, a0, a1, b0, b1]; ring
      have him : -(3 * u 1) - c 1 * ((u 0 + 2) ^ 2 + u 1 ^ 2) =
          -(Q * (u 0 + 2) - P * u 1) := by dsimp only [P, Q, a0, a1, b0, b1]; ring
      have hsub0 : -((2 * u 0 + 1) * (u 0 + 2) + 2 * u 1 ^ 2) / ((u 0 + 2) ^ 2 + u 1 ^ 2) - c 0 =
          (-((2 * u 0 + 1) * (u 0 + 2) + 2 * u 1 ^ 2) - c 0 * ((u 0 + 2) ^ 2 + u 1 ^ 2)) /
            ((u 0 + 2) ^ 2 + u 1 ^ 2) := by field_simp [hd.ne']
      have hsub1 : -(3 * u 1) / ((u 0 + 2) ^ 2 + u 1 ^ 2) - c 1 =
          (-(3 * u 1) - c 1 * ((u 0 + 2) ^ 2 + u 1 ^ 2)) / ((u 0 + 2) ^ 2 + u 1 ^ 2) := by
        field_simp [hd.ne']
      rw [hsub0, hsub1, hre, him]
      exact sq_sum_div_identity_neg P Q (u 0 + 2) (u 1) hd.ne'
    have hconst : (a0 * b0 + a1 * b1 - 2 * r ^ 2) ^ 2 + (a0 * b1 - a1 * b0) ^ 2 - (3 * r) ^ 2 =
        A * (b0 ^ 2 + b1 ^ 2 - 4 * r ^ 2) := by dsimp only [A, a0, a1, b0, b1]; ring
    have hrhs : A * (‖u - c'‖ ^ 2 - r' ^ 2) =
        A * (u 0 ^ 2 + u 1 ^ 2) + 2 * (a0 * b0 + a1 * b1 - 2 * r ^ 2) * u 0 +
          2 * (a0 * b1 - a1 * b0) * u 1 + (b0 ^ 2 + b1 ^ 2 - 4 * r ^ 2) := by
      rw [euc2_norm_sq_expand]
      simp only [PiLp.sub_apply, c', r', Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [quad_complete_sq_neg A (a0 * b0 + a1 * b1 - 2 * r ^ 2) (a0 * b1 - a1 * b0) (3 * r) (u 0) (u 1) hA_pos.ne',
        hconst, mul_div_cancel_left₀ _ hA_pos.ne']
    rw [mul_sub, hstep1, hrhs]
    exact quad_expand_neg a0 a1 b0 b1 r (u 0) (u 1)
  have hcr'_lt1 : ‖c'‖ + r' < 1 := by
    have hdist_zero : ‖c'‖ < 1 := by
      have hA_ge : (5 / 2 : ℝ) < A := by
        have ha0 : 7 / 4 < a0 := by dsimp [a0]; linarith [(abs_lt.mp hc0).1]
        have hr1 : r < 1 / 4 := by linarith [norm_nonneg c]
        dsimp only [A]; nlinarith only [ha0, hr0, hr1, sq_nonneg a1]
      have hnum_le : (a0 * b0 + a1 * b1 - 2 * r ^ 2) ^ 2 + (a0 * b1 - a1 * b0) ^ 2 < A ^ 2 := by
        have h1 : (a0 * b0 + a1 * b1 - 2 * r ^ 2) ^ 2 + (a0 * b1 - a1 * b0) ^ 2 =
            A * (b0 ^ 2 + b1 ^ 2 - 4 * r ^ 2) + 9 * r ^ 2 := by dsimp only [A, a0, a1, b0, b1]; ring
        rw [h1]
        have hb : b0 ^ 2 + b1 ^ 2 ≤ 9 / 4 := by
          have hc_sq : c 0 ^ 2 + c 1 ^ 2 < 1 / 16 := by
            rw [← euc2_norm_sq_expand]; nlinarith only [hcr, hr0, norm_nonneg c]
          dsimp only [b0, b1]; nlinarith only [hc_sq, (abs_lt.mp hc0).2]
        have hr1 : r < 1 / 4 := by linarith [norm_nonneg c]
        nlinarith only [hA_ge, hb, hr0, hr1]
      have hsq : ‖c'‖ ^ 2 < 1 := by
        rw [euc2_norm_sq_expand]; simp only [c', Matrix.cons_val_zero, Matrix.cons_val_one]
        rw [div_pow, div_pow, ← add_div, div_lt_one (sq_pos_of_pos hA_pos)]
        have heq : (-(a0 * b0 + a1 * b1 - 2 * r ^ 2)) ^ 2 + (-(a0 * b1 - a1 * b0)) ^ 2 =
            (a0 * b0 + a1 * b1 - 2 * r ^ 2) ^ 2 + (a0 * b1 - a1 * b0) ^ 2 := by ring
        rwa [heq]
      nlinarith only [hsq, norm_nonneg c']
    by_cases hc'0 : c' = 0
    · rw [hc'0, norm_zero, zero_add]
      have hA_ge : (5 / 2 : ℝ) < A := by
        have ha0 : 7 / 4 < a0 := by dsimp [a0]; linarith [(abs_lt.mp hc0).1]
        have hr1 : r < 1 / 4 := by linarith [norm_nonneg c]
        dsimp only [A]; nlinarith only [ha0, hr0, hr1, sq_nonneg a1]
      have hr1 : r < 1 / 4 := by linarith [norm_nonneg c]
      dsimp only [r']; rw [div_lt_one hA_pos]; linarith
    · let e : Euc2 := ‖c'‖⁻¹ • c'
      have he1 : ‖e‖ = 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (norm_pos_iff.mpr hc'0),
          inv_mul_cancel₀ (norm_pos_iff.mpr hc'0).ne']
      by_contra hge; push Not at hge
      let u1 : Euc2 := e
      have hu1_norm : ‖u1‖ = 1 := he1
      have hsub_u1 : ‖u1 - c'‖ = 1 - ‖c'‖ := by
        have hEq : u1 - c' = (1 - ‖c'‖) • e := by
          dsimp only [u1, e]
          rw [sub_smul, one_smul, smul_smul, mul_inv_cancel₀ (norm_pos_iff.mpr hc'0).ne', one_smul]
        rw [hEq, norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith), he1, mul_one]
      have hle_r' : ‖u1 - c'‖ ≤ r' := by rw [hsub_u1]; linarith
      have hk := hkey u1 hu1_norm.le
      have hR_le : A * (‖u1 - c'‖ ^ 2 - r' ^ 2) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hA_pos.le (by nlinarith only [hle_r', hr'_pos, norm_nonneg (u1 - c')])
      have hL_le : ‖mobiusNeg2D u1 - c‖ ^ 2 - r ^ 2 ≤ 0 := by
        have hd := mobiusNeg2D_denom_pos (by linarith : ‖u1‖ < 3 / 2)
        nlinarith only [hk, hR_le, hd]
      have hdist_le : ‖mobiusNeg2D u1 - c‖ ≤ r := by nlinarith only [hL_le, hr0, norm_nonneg (mobiusNeg2D u1 - c)]
      have hmn1 : ‖mobiusNeg2D u1‖ = 1 := mobiusNeg2D_norm_eq_one_of hu1_norm
      have htri : ‖mobiusNeg2D u1‖ ≤ ‖mobiusNeg2D u1 - c‖ + ‖c‖ := by
        simpa using norm_add_le (mobiusNeg2D u1 - c) c
      linarith
  refine ⟨c', r', hr'_pos, hcr'_lt1, fun u hu => ?_⟩
  have hk := hkey u hu
  have hd : 0 < (u 0 + 2) ^ 2 + u 1 ^ 2 := mobiusNeg2D_denom_pos (by linarith)
  constructor
  · constructor <;> intro h
    · have h1 : ‖mobiusNeg2D u - c‖ ^ 2 - r ^ 2 < 0 := by nlinarith only [h, hr0, norm_nonneg (mobiusNeg2D u - c)]
      have h2 : A * (‖u - c'‖ ^ 2 - r' ^ 2) < 0 := by rw [← hk]; exact mul_neg_of_pos_of_neg hd h1
      have h3 : ‖u - c'‖ ^ 2 - r' ^ 2 < 0 := by nlinarith only [h2, hA_pos]
      nlinarith only [h3, hr'_pos, norm_nonneg (u - c')]
    · have h1 : ‖u - c'‖ ^ 2 - r' ^ 2 < 0 := by nlinarith only [h, hr'_pos, norm_nonneg (u - c')]
      have h2 : ((u 0 + 2) ^ 2 + u 1 ^ 2) * (‖mobiusNeg2D u - c‖ ^ 2 - r ^ 2) < 0 := by
        rw [hk]; exact mul_neg_of_pos_of_neg hA_pos h1
      have h3 : ‖mobiusNeg2D u - c‖ ^ 2 - r ^ 2 < 0 := by nlinarith only [h2, hd]
      nlinarith only [h3, hr0, norm_nonneg (mobiusNeg2D u - c)]
  · constructor <;> intro h
    · have h1 : ‖mobiusNeg2D u - c‖ ^ 2 - r ^ 2 = 0 := by rw [h]; ring
      rw [h1, mul_zero] at hk
      have h2 : ‖u - c'‖ ^ 2 - r' ^ 2 = 0 := (mul_eq_zero.mp hk.symm).resolve_left hA_pos.ne'
      nlinarith only [h2, hr'_pos, norm_nonneg (u - c')]
    · have h1 : ‖u - c'‖ ^ 2 - r' ^ 2 = 0 := by rw [h]; ring
      rw [h1, mul_zero] at hk
      have h2 : ‖mobiusNeg2D u - c‖ ^ 2 - r ^ 2 = 0 := (mul_eq_zero.mp hk).resolve_left hd.ne'
      nlinarith only [h2, hr0, norm_nonneg (mobiusNeg2D u - c)]

/-- Anti-holomorphic Möbius disc automorphism `u ↦ (3ū - 2)/(3 - 2ū)` matching `mobiusPants2D` on `pantsHolePos32`. -/
def mobiusPos2D (u : Euc2) : Euc2 :=
  let d : ℝ := (3 - 2 * u 0) ^ 2 + 4 * u 1 ^ 2
  WithLp.toLp 2 ![((3 * u 0 - 2) * (3 - 2 * u 0) - 6 * u 1 ^ 2) / d, -(5 * u 1) / d]

/-- Inverse `z ↦ (3z̄ + 2)/(2z̄ + 3)` of `mobiusPos2D`. -/
def mobiusPos2DInv (z : Euc2) : Euc2 :=
  let d : ℝ := (2 * z 0 + 3) ^ 2 + 4 * z 1 ^ 2
  WithLp.toLp 2 ![((3 * z 0 + 2) * (2 * z 0 + 3) + 6 * z 1 ^ 2) / d, -(5 * z 1) / d]

private lemma mobiusPos2D_denom_pos {u : Euc2} (hu : ‖u‖ < 5 / 4) :
    0 < (3 - 2 * u 0) ^ 2 + 4 * u 1 ^ 2 := by
  have h0 : |u 0| < 5 / 4 := lt_of_le_of_lt (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le u (0 : Fin 2)) hu
  have hpos : 0 < 3 - 2 * u 0 := by linarith [(abs_lt.mp h0).2]
  nlinarith [sq_nonneg (u 1)]

private lemma mobiusPos2DInv_denom_pos {z : Euc2} (hz : ‖z‖ < 5 / 4) :
    0 < (2 * z 0 + 3) ^ 2 + 4 * z 1 ^ 2 := by
  have h0 : |z 0| < 5 / 4 := lt_of_le_of_lt (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le z (0 : Fin 2)) hz
  have hpos : 0 < 2 * z 0 + 3 := by linarith [(abs_lt.mp h0).1]
  nlinarith [sq_nonneg (z 1)]

lemma mobiusPos2D_norm_sq {u : Euc2} (hu : ‖u‖ < 5 / 4) :
    ‖mobiusPos2D u‖ ^ 2 = ((3 * u 0 - 2) ^ 2 + (3 * u 1) ^ 2) / ((3 - 2 * u 0) ^ 2 + 4 * u 1 ^ 2) := by
  have hd : 0 < (3 - 2 * u 0) ^ 2 + 4 * u 1 ^ 2 := mobiusPos2D_denom_pos hu
  rw [euc2_norm_sq_expand]
  simp only [mobiusPos2D, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [div_pow, div_pow, ← add_div, div_eq_div_iff (pow_ne_zero 2 hd.ne') hd.ne']; ring

lemma mobiusPos2D_one_sub_norm_sq {u : Euc2} (hu : ‖u‖ < 5 / 4) :
    1 - ‖mobiusPos2D u‖ ^ 2 = 5 * (1 - ‖u‖ ^ 2) / ((3 - 2 * u 0) ^ 2 + 4 * u 1 ^ 2) := by
  have hd : 0 < (3 - 2 * u 0) ^ 2 + 4 * u 1 ^ 2 := mobiusPos2D_denom_pos hu
  rw [mobiusPos2D_norm_sq hu, euc2_norm_sq_expand, one_sub_div hd.ne', div_eq_div_iff hd.ne' hd.ne']; ring

lemma mobiusPos2D_norm_le_one_iff {u : Euc2} (hu : ‖u‖ < 5 / 4) :
    ‖mobiusPos2D u‖ ≤ 1 ↔ ‖u‖ ≤ 1 := by
  have hd : 0 < (3 - 2 * u 0) ^ 2 + 4 * u 1 ^ 2 := mobiusPos2D_denom_pos hu
  have h := mobiusPos2D_one_sub_norm_sq hu
  constructor <;> intro hle
  · have hnn : 0 ≤ 5 * (1 - ‖u‖ ^ 2) / ((3 - 2 * u 0) ^ 2 + 4 * u 1 ^ 2) := by
      rw [← h]; nlinarith [norm_nonneg (mobiusPos2D u)]
    have hnum : 0 ≤ 5 * (1 - ‖u‖ ^ 2) := (div_nonneg_iff.mp hnn).resolve_right (fun hc => by linarith [hc.2]) |>.1
    nlinarith [norm_nonneg u]
  · have hnn : 0 ≤ 1 - ‖mobiusPos2D u‖ ^ 2 := by
      rw [h]; exact div_nonneg (by nlinarith [norm_nonneg u]) hd.le
    nlinarith [norm_nonneg (mobiusPos2D u)]

lemma mobiusPos2D_norm_lt_one_iff {u : Euc2} (hu : ‖u‖ < 5 / 4) :
    ‖mobiusPos2D u‖ < 1 ↔ ‖u‖ < 1 := by
  have hd : 0 < (3 - 2 * u 0) ^ 2 + 4 * u 1 ^ 2 := mobiusPos2D_denom_pos hu
  have h := mobiusPos2D_one_sub_norm_sq hu
  constructor <;> intro hlt
  · have hpos : 0 < 5 * (1 - ‖u‖ ^ 2) / ((3 - 2 * u 0) ^ 2 + 4 * u 1 ^ 2) := by
      rw [← h]; nlinarith [norm_nonneg (mobiusPos2D u)]
    have hnum : 0 < 5 * (1 - ‖u‖ ^ 2) := (div_pos_iff.mp hpos).resolve_right (fun hc => by linarith [hc.2]) |>.1
    nlinarith [norm_nonneg u]
  · have hpos : 0 < 1 - ‖mobiusPos2D u‖ ^ 2 := by
      rw [h]; exact div_pos (by nlinarith [norm_nonneg u]) hd
    nlinarith [norm_nonneg (mobiusPos2D u)]

lemma mobiusPos2D_norm_eq_one_of {u : Euc2} (hu : ‖u‖ = 1) : ‖mobiusPos2D u‖ = 1 := by
  have h := mobiusPos2D_one_sub_norm_sq (by linarith : ‖u‖ < 5 / 4)
  rw [hu] at h; norm_num at h
  nlinarith [norm_nonneg (mobiusPos2D u)]

lemma mobiusPos2D_leftInv {u : Euc2} (hu : ‖u‖ < 5 / 4) :
    mobiusPos2DInv (mobiusPos2D u) = u := by
  have hd : 0 < (3 - 2 * u 0) ^ 2 + 4 * u 1 ^ 2 := mobiusPos2D_denom_pos hu
  have hdn : (3 - 2 * u 0) ^ 2 + 4 * u 1 ^ 2 ≠ 0 := hd.ne'
  have h0_eq : 2 * mobiusPos2D u 0 + 3 =
      (2 * ((3 * u 0 - 2) * (3 - 2 * u 0) - 6 * u 1 ^ 2) + 3 * ((3 - 2 * u 0) ^ 2 + 4 * u 1 ^ 2)) /
        ((3 - 2 * u 0) ^ 2 + 4 * u 1 ^ 2) := by
    simp only [mobiusPos2D, Matrix.cons_val_zero]; rw [mul_div_assoc', div_add' _ _ _ hdn]
  have h3_eq : 3 * mobiusPos2D u 0 + 2 =
      (3 * ((3 * u 0 - 2) * (3 - 2 * u 0) - 6 * u 1 ^ 2) + 2 * ((3 - 2 * u 0) ^ 2 + 4 * u 1 ^ 2)) /
        ((3 - 2 * u 0) ^ 2 + 4 * u 1 ^ 2) := by
    simp only [mobiusPos2D, Matrix.cons_val_zero]; rw [mul_div_assoc', div_add' _ _ _ hdn]
  have h1_eq : mobiusPos2D u 1 = -(5 * u 1) / ((3 - 2 * u 0) ^ 2 + 4 * u 1 ^ 2) := by
    simp only [mobiusPos2D, Matrix.cons_val_one, Matrix.cons_val_zero]
  have hd2_eq : (2 * mobiusPos2D u 0 + 3) ^ 2 + 4 * (mobiusPos2D u 1) ^ 2 =
      25 / ((3 - 2 * u 0) ^ 2 + 4 * u 1 ^ 2) := by
    rw [h0_eq, h1_eq]
    rw [div_pow, div_pow, mul_div_assoc', ← add_div, div_eq_div_iff (pow_ne_zero 2 hdn) hdn]; ring
  ext i; fin_cases i
  · change ((3 * mobiusPos2D u 0 + 2) * (2 * mobiusPos2D u 0 + 3) + 6 * (mobiusPos2D u 1) ^ 2) /
        ((2 * mobiusPos2D u 0 + 3) ^ 2 + 4 * (mobiusPos2D u 1) ^ 2) = u 0
    rw [hd2_eq, h3_eq, h0_eq, h1_eq]
    rw [div_mul_div_comm, div_pow, mul_div_assoc', ← sq, ← add_div,
      div_eq_iff (div_ne_zero (by norm_num) hdn), mul_div_assoc', div_eq_div_iff (pow_ne_zero 2 hdn) hdn]; ring
  · change -(5 * mobiusPos2D u 1) / ((2 * mobiusPos2D u 0 + 3) ^ 2 + 4 * (mobiusPos2D u 1) ^ 2) = u 1
    rw [hd2_eq, h1_eq, mul_div_assoc', ← neg_div, div_div_div_cancel_right₀ hdn]; ring

lemma mobiusPos2D_rightInv {z : Euc2} (hz : ‖z‖ < 5 / 4) :
    mobiusPos2D (mobiusPos2DInv z) = z := by
  have hd : 0 < (2 * z 0 + 3) ^ 2 + 4 * z 1 ^ 2 := mobiusPos2DInv_denom_pos hz
  have hdn : (2 * z 0 + 3) ^ 2 + 4 * z 1 ^ 2 ≠ 0 := hd.ne'
  have h0_eq : 3 - 2 * mobiusPos2DInv z 0 =
      (3 * ((2 * z 0 + 3) ^ 2 + 4 * z 1 ^ 2) - 2 * ((3 * z 0 + 2) * (2 * z 0 + 3) + 6 * z 1 ^ 2)) /
        ((2 * z 0 + 3) ^ 2 + 4 * z 1 ^ 2) := by
    simp only [mobiusPos2DInv, Matrix.cons_val_zero]; rw [mul_div_assoc', sub_div' hdn]
  have h3_eq : 3 * mobiusPos2DInv z 0 - 2 =
      (3 * ((3 * z 0 + 2) * (2 * z 0 + 3) + 6 * z 1 ^ 2) - 2 * ((2 * z 0 + 3) ^ 2 + 4 * z 1 ^ 2)) /
        ((2 * z 0 + 3) ^ 2 + 4 * z 1 ^ 2) := by
    simp only [mobiusPos2DInv, Matrix.cons_val_zero]; rw [mul_div_assoc', div_sub' hdn]; congr 1; ring
  have h1_eq : mobiusPos2DInv z 1 = -(5 * z 1) / ((2 * z 0 + 3) ^ 2 + 4 * z 1 ^ 2) := by
    simp only [mobiusPos2DInv, Matrix.cons_val_one, Matrix.cons_val_zero]
  have hd2_eq : (3 - 2 * mobiusPos2DInv z 0) ^ 2 + 4 * (mobiusPos2DInv z 1) ^ 2 =
      25 / ((2 * z 0 + 3) ^ 2 + 4 * z 1 ^ 2) := by
    rw [h0_eq, h1_eq]
    rw [div_pow, div_pow, mul_div_assoc', ← add_div, div_eq_div_iff (pow_ne_zero 2 hdn) hdn]; ring
  ext i; fin_cases i
  · change ((3 * mobiusPos2DInv z 0 - 2) * (3 - 2 * mobiusPos2DInv z 0) - 6 * (mobiusPos2DInv z 1) ^ 2) /
        ((3 - 2 * mobiusPos2DInv z 0) ^ 2 + 4 * (mobiusPos2DInv z 1) ^ 2) = z 0
    rw [hd2_eq, h3_eq, h0_eq, h1_eq]
    rw [div_mul_div_comm, div_pow, mul_div_assoc', ← sq, ← sub_div,
      div_eq_iff (div_ne_zero (by norm_num) hdn), mul_div_assoc', div_eq_div_iff (pow_ne_zero 2 hdn) hdn]; ring
  · change -(5 * mobiusPos2DInv z 1) / ((3 - 2 * mobiusPos2DInv z 0) ^ 2 + 4 * (mobiusPos2DInv z 1) ^ 2) = z 1
    rw [hd2_eq, h1_eq, mul_div_assoc', ← neg_div, div_div_div_cancel_right₀ hdn]; ring

lemma contDiffOn_mobiusPos2D : ContDiffOn ℝ ∞ mobiusPos2D {u : Euc2 | ‖u‖ < 5 / 4} := by
  let p0 : Euc2 → ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)
  let p1 : Euc2 → ℝ := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)
  let U : Set Euc2 := {u : Euc2 | ‖u‖ < 5 / 4}
  have hp0 : ContDiffOn ℝ ∞ p0 U := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.contDiffOn
  have hp1 : ContDiffOn ℝ ∞ p1 U := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.contDiffOn
  have hd : ContDiffOn ℝ ∞ (fun u => (3 - 2 * p0 u) ^ 2 + 4 * p1 u ^ 2) U :=
    ((contDiffOn_const.sub (contDiffOn_const.mul hp0)).pow 2).add (contDiffOn_const.mul (hp1.pow 2))
  have hdnz : ∀ u ∈ U, (3 - 2 * p0 u) ^ 2 + 4 * p1 u ^ 2 ≠ 0 := fun u hu => (mobiusPos2D_denom_pos hu).ne'
  have hpi : ContDiffOn ℝ ∞
      (fun u => fun i : Fin 2 => ![((3 * p0 u - 2) * (3 - 2 * p0 u) - 6 * p1 u ^ 2) / ((3 - 2 * p0 u) ^ 2 + 4 * p1 u ^ 2),
        -(5 * p1 u) / ((3 - 2 * p0 u) ^ 2 + 4 * p1 u ^ 2)] i) U := by
    refine contDiffOn_pi.mpr fun i => ?_
    fin_cases i
    · exact ((((contDiffOn_const.mul hp0).sub contDiffOn_const).mul
        (contDiffOn_const.sub (contDiffOn_const.mul hp0))).sub (contDiffOn_const.mul (hp1.pow 2))).div hd hdnz
    · exact ((contDiffOn_const.mul hp1).neg).div hd hdnz
  exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp_contDiffOn hpi

lemma contDiffOn_mobiusPos2DInv : ContDiffOn ℝ ∞ mobiusPos2DInv {z : Euc2 | ‖z‖ < 5 / 4} := by
  let p0 : Euc2 → ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)
  let p1 : Euc2 → ℝ := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)
  let U : Set Euc2 := {z : Euc2 | ‖z‖ < 5 / 4}
  have hp0 : ContDiffOn ℝ ∞ p0 U := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.contDiffOn
  have hp1 : ContDiffOn ℝ ∞ p1 U := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.contDiffOn
  have hd : ContDiffOn ℝ ∞ (fun z => (2 * p0 z + 3) ^ 2 + 4 * p1 z ^ 2) U :=
    (((contDiffOn_const.mul hp0).add contDiffOn_const).pow 2).add (contDiffOn_const.mul (hp1.pow 2))
  have hdnz : ∀ z ∈ U, (2 * p0 z + 3) ^ 2 + 4 * p1 z ^ 2 ≠ 0 := fun z hz => (mobiusPos2DInv_denom_pos hz).ne'
  have hpi : ContDiffOn ℝ ∞
      (fun z => fun i : Fin 2 => ![((3 * p0 z + 2) * (2 * p0 z + 3) + 6 * p1 z ^ 2) / ((2 * p0 z + 3) ^ 2 + 4 * p1 z ^ 2),
        -(5 * p1 z) / ((2 * p0 z + 3) ^ 2 + 4 * p1 z ^ 2)] i) U := by
    refine contDiffOn_pi.mpr fun i => ?_
    fin_cases i
    · exact ((((contDiffOn_const.mul hp0).add contDiffOn_const).mul
        ((contDiffOn_const.mul hp0).add contDiffOn_const)).add (contDiffOn_const.mul (hp1.pow 2))).div hd hdnz
    · exact ((contDiffOn_const.mul hp1).neg).div hd hdnz
  exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp_contDiffOn hpi

lemma mobiusPos2D_pants_match {θ : Euc2} (hθ : ‖θ‖ = 1) :
    mobiusPants2D (pantsHolePos32 + (3 / 10 : ℝ) • θ) = (3 / 2 : ℝ) • mobiusPos2D θ := by
  have hsq : θ 0 ^ 2 + θ 1 ^ 2 = 1 := by rw [← euc2_norm_sq_expand, hθ]; norm_num
  have hd : 0 < (3 - 2 * θ 0) ^ 2 + 4 * θ 1 ^ 2 := mobiusPos2D_denom_pos (by linarith)
  have hd_pants : 4 * ((-(1 / 5 : ℝ) + (3 / 10 : ℝ) * θ 0) ^ 2 + ((3 / 10 : ℝ) * θ 1) ^ 2) =
      ((3 - 2 * θ 0) ^ 2 + 4 * θ 1 ^ 2) / 25 := by nlinarith [hsq]
  ext i; fin_cases i
  · simp only [Fin.zero_eta, mobiusPants2D, mobiusPos2D, pantsHolePos32, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue, zero_add]
    apply mul_right_cancel₀ hd.ne'
    rw [hd_pants, div_div_eq_mul_div, add_mul, div_mul_cancel₀ _ hd.ne', mul_div_assoc', div_mul_cancel₀ _ hd.ne']
    nlinarith only [hsq]
  · simp only [Fin.mk_one, mobiusPants2D, mobiusPos2D, pantsHolePos32, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue, zero_add]
    apply mul_right_cancel₀ hd.ne'
    rw [hd_pants, div_div_eq_mul_div, div_mul_cancel₀ _ hd.ne', mul_div_assoc', div_mul_cancel₀ _ hd.ne']
    ring

/-- Exact preimage of any small disc `closedBall c r` (`‖c‖ + r < 1/4`) under `mobiusPos2D` is a Euclidean disc! -/
lemma mobiusPos2D_preimage_ball {c : Euc2} {r : ℝ} (hr0 : 0 < r) (hcr : ‖c‖ + r < 1 / 4) :
    ∃ (c' : Euc2) (r' : ℝ), 0 < r' ∧ ‖c'‖ + r' < 1 ∧
      ∀ u : Euc2, ‖u‖ ≤ 1 →
        (‖mobiusPos2D u - c‖ < r ↔ ‖u - c'‖ < r') ∧
        (‖mobiusPos2D u - c‖ = r ↔ ‖u - c'‖ = r') := by
  let a0 : ℝ := 3 + 2 * c 0; let a1 : ℝ := 2 * c 1
  let b0 : ℝ := -(2 + 3 * c 0); let b1 : ℝ := -(3 * c 1)
  let A : ℝ := a0 ^ 2 + a1 ^ 2 - 4 * r ^ 2
  have hc0 : |c 0| < 1 / 4 := lt_of_le_of_lt (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le c (0 : Fin 2)) (by linarith)
  have hc1 : |c 1| < 1 / 4 := lt_of_le_of_lt (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le c (1 : Fin 2)) (by linarith)
  have hr1 : r < 1 / 4 := by linarith [norm_nonneg c]
  have hA_ge : (5 : ℝ) < A := by
    have ha0 : 5 / 2 < a0 := by dsimp [a0]; linarith [(abs_lt.mp hc0).1]
    dsimp only [A]; nlinarith [sq_nonneg a1]
  have hA_pos : 0 < A := by linarith
  -- In `ℂ`, `|(a0 + i a1) ū + (b0 + i b1)|² - r² |2 ū - 3|² = A |u - c'|² - 25 r² / A`,
  -- with `w₀ = -(ā b + 6 r²) / A` and `c' = w̄₀` (so `c'₀ = -(a0 b0 + a1 b1 + 6 r²)/A`, `c'₁ = (a0 b1 - a1 b0)/A`).
  let c' : Euc2 := WithLp.toLp 2 ![-(a0 * b0 + a1 * b1 + 6 * r ^ 2) / A, (a0 * b1 - a1 * b0) / A]
  let r' : ℝ := 5 * r / A
  have hr'_pos : 0 < r' := div_pos (by linarith) hA_pos
  have hkey : ∀ u : Euc2, ‖u‖ ≤ 1 →
      ((3 - 2 * u 0) ^ 2 + 4 * u 1 ^ 2) * (‖mobiusPos2D u - c‖ ^ 2 - r ^ 2) =
        A * (‖u - c'‖ ^ 2 - r' ^ 2) := fun u hu => by
    have hd : 0 < (3 - 2 * u 0) ^ 2 + 4 * u 1 ^ 2 := mobiusPos2D_denom_pos (by linarith)
    let P : ℝ := a0 * u 0 + a1 * u 1 + b0
    let Q : ℝ := -(a0 * u 1) + a1 * u 0 + b1
    have hstep1 : ((3 - 2 * u 0) ^ 2 + 4 * u 1 ^ 2) * ‖mobiusPos2D u - c‖ ^ 2 = P ^ 2 + Q ^ 2 := by
      rw [euc2_norm_sq_expand]
      simp only [PiLp.sub_apply, mobiusPos2D, Matrix.cons_val_zero, Matrix.cons_val_one]
      have hre : ((3 * u 0 - 2) * (3 - 2 * u 0) - 6 * u 1 ^ 2) - c 0 * ((3 - 2 * u 0) ^ 2 + 4 * u 1 ^ 2) =
          P * (3 - 2 * u 0) + Q * (2 * u 1) := by dsimp only [P, Q, a0, a1, b0, b1]; ring
      have him : -(5 * u 1) - c 1 * ((3 - 2 * u 0) ^ 2 + 4 * u 1 ^ 2) =
          Q * (3 - 2 * u 0) - P * (2 * u 1) := by dsimp only [P, Q, a0, a1, b0, b1]; ring
      have hsub0 : ((3 * u 0 - 2) * (3 - 2 * u 0) - 6 * u 1 ^ 2) / ((3 - 2 * u 0) ^ 2 + 4 * u 1 ^ 2) - c 0 =
          (((3 * u 0 - 2) * (3 - 2 * u 0) - 6 * u 1 ^ 2) - c 0 * ((3 - 2 * u 0) ^ 2 + 4 * u 1 ^ 2)) /
            ((3 - 2 * u 0) ^ 2 + 4 * u 1 ^ 2) := by rw [div_sub' hd.ne']; congr 1; ring
      have hsub1 : -(5 * u 1) / ((3 - 2 * u 0) ^ 2 + 4 * u 1 ^ 2) - c 1 =
          (-(5 * u 1) - c 1 * ((3 - 2 * u 0) ^ 2 + 4 * u 1 ^ 2)) / ((3 - 2 * u 0) ^ 2 + 4 * u 1 ^ 2) := by
        rw [div_sub' hd.ne']; congr 1; ring
      rw [hsub0, hsub1, hre, him]
      have hd2 : (3 - 2 * u 0) ^ 2 + (2 * u 1) ^ 2 = (3 - 2 * u 0) ^ 2 + 4 * u 1 ^ 2 := by ring
      rw [← hd2]
      exact sq_sum_div_identity_pos P Q (3 - 2 * u 0) (2 * u 1) (by linarith)
    have hconst : (a0 * b0 + a1 * b1 + 6 * r ^ 2) ^ 2 + (a0 * b1 - a1 * b0) ^ 2 - (5 * r) ^ 2 =
        A * (b0 ^ 2 + b1 ^ 2 - 9 * r ^ 2) := by dsimp only [A, a0, a1, b0, b1]; ring
    have hrhs : A * (‖u - c'‖ ^ 2 - r' ^ 2) =
        A * (u 0 ^ 2 + u 1 ^ 2) + 2 * (a0 * b0 + a1 * b1 + 6 * r ^ 2) * u 0 -
          2 * (a0 * b1 - a1 * b0) * u 1 + (b0 ^ 2 + b1 ^ 2 - 9 * r ^ 2) := by
      rw [euc2_norm_sq_expand]
      simp only [PiLp.sub_apply, c', r', Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [quad_complete_sq_pos A (a0 * b0 + a1 * b1 + 6 * r ^ 2) (a0 * b1 - a1 * b0) (5 * r) (u 0) (u 1) hA_pos.ne',
        hconst, mul_div_cancel_left₀ _ hA_pos.ne']
    rw [mul_sub, hstep1, hrhs]
    exact quad_expand_pos a0 a1 b0 b1 r (u 0) (u 1)
  have hcr'_lt1 : ‖c'‖ + r' < 1 := by
    have hdist_zero : ‖c'‖ < 1 := by
      have hnum_le : (a0 * b0 + a1 * b1 + 6 * r ^ 2) ^ 2 + (a0 * b1 - a1 * b0) ^ 2 < A ^ 2 := by
        have h1 : (a0 * b0 + a1 * b1 + 6 * r ^ 2) ^ 2 + (a0 * b1 - a1 * b0) ^ 2 =
            A * (b0 ^ 2 + b1 ^ 2 - 9 * r ^ 2) + 25 * r ^ 2 := by dsimp only [A, a0, a1, b0, b1]; ring
        rw [h1]
        have hb_lt_A : b0 ^ 2 + b1 ^ 2 - 9 * r ^ 2 + 25 * r ^ 2 / A < A := by
          have hdiff : (a0 ^ 2 + a1 ^ 2) - (b0 ^ 2 + b1 ^ 2) = 5 * (1 - (c 0 ^ 2 + c 1 ^ 2)) := by
            dsimp only [a0, a1, b0, b1]; ring
          have hcsq : c 0 ^ 2 + c 1 ^ 2 < 1 / 16 := by
            rw [← euc2_norm_sq_expand]; nlinarith only [hcr, hr0, norm_nonneg c]
          have h25 : 25 * r ^ 2 / A < 1 := by rw [div_lt_one hA_pos]; nlinarith only [hr0, hr1, hA_ge]
          dsimp only [A]; nlinarith only [hdiff, hcsq, h25, hr0, hr1]
        have hmul := mul_lt_mul_of_pos_left hb_lt_A hA_pos
        have hdiv : A * (25 * r ^ 2 / A) = 25 * r ^ 2 := mul_div_cancel₀ _ hA_pos.ne'
        nlinarith only [hmul, hdiv]
      have hsq : ‖c'‖ ^ 2 < 1 := by
        rw [euc2_norm_sq_expand]; simp only [c', Matrix.cons_val_zero, Matrix.cons_val_one]
        rw [div_pow, div_pow, ← add_div, div_lt_one (sq_pos_of_pos hA_pos)]
        have heq : (-(a0 * b0 + a1 * b1 + 6 * r ^ 2)) ^ 2 + (a0 * b1 - a1 * b0) ^ 2 =
            (a0 * b0 + a1 * b1 + 6 * r ^ 2) ^ 2 + (a0 * b1 - a1 * b0) ^ 2 := by ring
        rwa [heq]
      nlinarith only [hsq, norm_nonneg c']
    by_cases hc'0 : c' = 0
    · rw [hc'0, norm_zero, zero_add]
      dsimp only [r']; rw [div_lt_one hA_pos]; linarith
    · let e : Euc2 := ‖c'‖⁻¹ • c'
      have he1 : ‖e‖ = 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (norm_pos_iff.mpr hc'0),
          inv_mul_cancel₀ (norm_pos_iff.mpr hc'0).ne']
      by_contra hge; push Not at hge
      have hsub_e : ‖e - c'‖ = 1 - ‖c'‖ := by
        have hEq : e - c' = (1 - ‖c'‖) • e := by
          dsimp only [e]
          rw [sub_smul, one_smul, smul_smul, mul_inv_cancel₀ (norm_pos_iff.mpr hc'0).ne', one_smul]
        rw [hEq, norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith), he1, mul_one]
      have hle_r' : ‖e - c'‖ ≤ r' := by rw [hsub_e]; linarith
      have hk := hkey e he1.le
      have hR_le : A * (‖e - c'‖ ^ 2 - r' ^ 2) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hA_pos.le (by nlinarith only [hle_r', hr'_pos, norm_nonneg (e - c')])
      have hL_le : ‖mobiusPos2D e - c‖ ^ 2 - r ^ 2 ≤ 0 := by
        have hd := mobiusPos2D_denom_pos (by linarith : ‖e‖ < 5 / 4)
        nlinarith only [hk, hR_le, hd]
      have hdist_le : ‖mobiusPos2D e - c‖ ≤ r := by nlinarith only [hL_le, hr0, norm_nonneg (mobiusPos2D e - c)]
      have hmn1 : ‖mobiusPos2D e‖ = 1 := mobiusPos2D_norm_eq_one_of he1
      have htri : ‖mobiusPos2D e‖ ≤ ‖mobiusPos2D e - c‖ + ‖c‖ := by
        simpa using norm_add_le (mobiusPos2D e - c) c
      linarith
  refine ⟨c', r', hr'_pos, hcr'_lt1, fun u hu => ?_⟩
  have hk := hkey u hu
  have hd : 0 < (3 - 2 * u 0) ^ 2 + 4 * u 1 ^ 2 := mobiusPos2D_denom_pos (by linarith)
  constructor
  · constructor <;> intro h
    · have h1 : ‖mobiusPos2D u - c‖ ^ 2 - r ^ 2 < 0 := by nlinarith only [h, hr0, norm_nonneg (mobiusPos2D u - c)]
      have h2 : A * (‖u - c'‖ ^ 2 - r' ^ 2) < 0 := by rw [← hk]; exact mul_neg_of_pos_of_neg hd h1
      have h3 : ‖u - c'‖ ^ 2 - r' ^ 2 < 0 := by nlinarith only [h2, hA_pos]
      nlinarith only [h3, hr'_pos, norm_nonneg (u - c')]
    · have h1 : ‖u - c'‖ ^ 2 - r' ^ 2 < 0 := by nlinarith only [h, hr'_pos, norm_nonneg (u - c')]
      have h2 : ((3 - 2 * u 0) ^ 2 + 4 * u 1 ^ 2) * (‖mobiusPos2D u - c‖ ^ 2 - r ^ 2) < 0 := by
        rw [hk]; exact mul_neg_of_pos_of_neg hA_pos h1
      have h3 : ‖mobiusPos2D u - c‖ ^ 2 - r ^ 2 < 0 := by nlinarith only [h2, hd]
      nlinarith only [h3, hr0, norm_nonneg (mobiusPos2D u - c)]
  · constructor <;> intro h
    · have h1 : ‖mobiusPos2D u - c‖ ^ 2 - r ^ 2 = 0 := by rw [h]; ring
      rw [h1, mul_zero] at hk
      have h2 : ‖u - c'‖ ^ 2 - r' ^ 2 = 0 := (mul_eq_zero.mp hk.symm).resolve_left hA_pos.ne'
      nlinarith only [h2, hr'_pos, norm_nonneg (u - c')]
    · have h1 : ‖u - c'‖ ^ 2 - r' ^ 2 = 0 := by rw [h]; ring
      rw [h1, mul_zero] at hk
      have h2 : ‖mobiusPos2D u - c‖ ^ 2 - r ^ 2 = 0 := (mul_eq_zero.mp hk).resolve_left hd.ne'
      nlinarith only [h2, hr0, norm_nonneg (mobiusPos2D u - c)]

lemma mobiusPos2DInv_one_sub_norm_sq {z : Euc2} (hz : ‖z‖ < 5 / 4) :
    1 - ‖mobiusPos2DInv z‖ ^ 2 = 5 * (1 - ‖z‖ ^ 2) / ((2 * z 0 + 3) ^ 2 + 4 * z 1 ^ 2) := by
  have hd : 0 < (2 * z 0 + 3) ^ 2 + 4 * z 1 ^ 2 := mobiusPos2DInv_denom_pos hz
  rw [euc2_norm_sq_expand, euc2_norm_sq_expand]
  simp only [mobiusPos2DInv, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [div_pow, div_pow, ← add_div, one_sub_div (pow_ne_zero 2 hd.ne'),
    div_eq_div_iff (pow_ne_zero 2 hd.ne') hd.ne']; ring

lemma mobiusPos2DInv_norm_le_one {z : Euc2} (hz : ‖z‖ ≤ 1) : ‖mobiusPos2DInv z‖ ≤ 1 := by
  have hd : 0 < (2 * z 0 + 3) ^ 2 + 4 * z 1 ^ 2 := mobiusPos2DInv_denom_pos (by linarith)
  have h := mobiusPos2DInv_one_sub_norm_sq (by linarith : ‖z‖ < 5 / 4)
  have hnn : 0 ≤ 1 - ‖mobiusPos2DInv z‖ ^ 2 := by
    rw [h]; exact div_nonneg (by nlinarith [norm_nonneg z]) hd.le
  nlinarith [norm_nonneg (mobiusPos2DInv z)]

/-- Smooth automorphism of `ClosedD2` defined on `{‖u‖ < 5/4}` preserving small discs (used for both
`mobiusNeg2D` and `mobiusPos2D`). -/
structure DiscAuto2D where
  toFun : Euc2 → Euc2
  invFun : Euc2 → Euc2
  contDiffOn_toFun : ContDiffOn ℝ ∞ toFun {u : Euc2 | ‖u‖ < 5 / 4}
  contDiffOn_invFun : ContDiffOn ℝ ∞ invFun {u : Euc2 | ‖u‖ < 5 / 4}
  left_inv : ∀ u : Euc2, ‖u‖ < 5 / 4 → invFun (toFun u) = u
  right_inv : ∀ z : Euc2, ‖z‖ < 5 / 4 → toFun (invFun z) = z
  norm_le_one_iff : ∀ u : Euc2, ‖u‖ < 5 / 4 → (‖toFun u‖ ≤ 1 ↔ ‖u‖ ≤ 1)
  norm_lt_one_iff : ∀ u : Euc2, ‖u‖ < 5 / 4 → (‖toFun u‖ < 1 ↔ ‖u‖ < 1)
  inv_norm_le_one : ∀ z : Euc2, ‖z‖ ≤ 1 → ‖invFun z‖ ≤ 1
  preimage_ball : ∀ {c : Euc2} {r : ℝ}, 0 < r → ‖c‖ + r < 1 / 4 →
    ∃ (c' : Euc2) (r' : ℝ), 0 < r' ∧ ‖c'‖ + r' < 1 ∧
      ∀ u : Euc2, ‖u‖ ≤ 1 →
        (‖toFun u - c‖ < r ↔ ‖u - c'‖ < r') ∧
        (‖toFun u - c‖ = r ↔ ‖u - c'‖ = r')

namespace DiscAuto2D

def mobiusNeg : DiscAuto2D where
  toFun := mobiusNeg2D
  invFun := mobiusNeg2D
  contDiffOn_toFun := contDiffOn_mobiusNeg2D.mono fun u hu => lt_trans (show ‖u‖ < 5 / 4 from hu) (by norm_num)
  contDiffOn_invFun := contDiffOn_mobiusNeg2D.mono fun u hu => lt_trans (show ‖u‖ < 5 / 4 from hu) (by norm_num)
  left_inv := fun _ hu => mobiusNeg2D_invol (by linarith)
  right_inv := fun _ hz => mobiusNeg2D_invol (by linarith)
  norm_le_one_iff := fun _ hu => mobiusNeg2D_norm_le_one_iff (by linarith)
  norm_lt_one_iff := fun _ hu => mobiusNeg2D_norm_lt_one_iff (by linarith)
  inv_norm_le_one := fun z hz => (mobiusNeg2D_norm_le_one_iff (by linarith)).mpr hz
  preimage_ball := mobiusNeg2D_preimage_ball

def mobiusPos : DiscAuto2D where
  toFun := mobiusPos2D
  invFun := mobiusPos2DInv
  contDiffOn_toFun := contDiffOn_mobiusPos2D
  contDiffOn_invFun := contDiffOn_mobiusPos2DInv
  left_inv := fun _ hu => mobiusPos2D_leftInv hu
  right_inv := fun _ hz => mobiusPos2D_rightInv hz
  norm_le_one_iff := fun _ hu => mobiusPos2D_norm_le_one_iff hu
  norm_lt_one_iff := fun _ hu => mobiusPos2D_norm_lt_one_iff hu
  inv_norm_le_one := fun _ hz => mobiusPos2DInv_norm_le_one hz
  preimage_ball := mobiusPos2D_preimage_ball

lemma norm_eq_one_of (ψ : DiscAuto2D) {u : Euc2} (hu : ‖u‖ = 1) : ‖ψ.toFun u‖ = 1 := by
  have hle : ‖ψ.toFun u‖ ≤ 1 := (ψ.norm_le_one_iff u (by linarith)).mpr hu.le
  have hge : ¬ ‖ψ.toFun u‖ < 1 := fun h => by
    have := (ψ.norm_lt_one_iff u (by linarith)).mp h; linarith
  linarith

lemma bijective_fderiv (ψ : DiscAuto2D) {u : Euc2} (hu : ‖u‖ ≤ 1) :
    Function.Bijective (fderiv ℝ ψ.toFun u) := by
  have hopen : IsOpen {x : Euc2 | ‖x‖ < 5 / 4} := isOpen_lt continuous_norm continuous_const
  have hu_lt : ‖u‖ < 5 / 4 := by linarith
  have hfu_lt : ‖ψ.toFun u‖ < 5 / 4 := by linarith [(ψ.norm_le_one_iff u hu_lt).mpr hu]
  have h1 : DifferentiableAt ℝ ψ.toFun u :=
    (ψ.contDiffOn_toFun.contDiffAt (hopen.mem_nhds hu_lt)).differentiableAt (by simp)
  have h2 : DifferentiableAt ℝ ψ.invFun (ψ.toFun u) :=
    (ψ.contDiffOn_invFun.contDiffAt (hopen.mem_nhds hfu_lt)).differentiableAt (by simp)
  have hcomp : fderiv ℝ ψ.invFun (ψ.toFun u) ∘L fderiv ℝ ψ.toFun u = ContinuousLinearMap.id ℝ Euc2 := by
    rw [← fderiv_comp u h2 h1]
    have hev : (ψ.invFun ∘ ψ.toFun) =ᶠ[𝓝 u] id :=
      Filter.eventually_of_mem (hopen.mem_nhds hu_lt) fun x hx => ψ.left_inv x hx
    rw [hev.fderiv_eq, fderiv_id]
  have hinj : Function.Injective (fderiv ℝ ψ.toFun u) := fun x y hxy => by
    have hx := congrArg (fun L : Euc2 →L[ℝ] Euc2 => L x) hcomp
    have hy := congrArg (fun L : Euc2 →L[ℝ] Euc2 => L y) hcomp
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at hx hy
    rw [← hx, hxy, hy]
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩

/-- Smooth radial cutoff `sat2D u = (1 - smoothTransition(4(‖u‖² - 11/10))) • u`, identically `u` on
`{‖u‖ < 21/20}` and strictly inside `{‖·‖ < 5/4}` on ALL of `Euc2`! -/
def sat2D (u : Euc2) : Euc2 :=
  (1 - Real.smoothTransition (4 * (‖u‖ ^ 2 - 23 / 20))) • u

lemma contDiff_sat2D : ContDiff ℝ ∞ sat2D := by
  unfold sat2D
  have hsq : ContDiff ℝ ∞ (fun u : Euc2 => ‖u‖ ^ 2) := by
    have hEq : (fun u : Euc2 => ‖u‖ ^ 2) = fun u => u 0 ^ 2 + u 1 ^ 2 := funext euc2_norm_sq_expand
    rw [hEq]
    exact ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.pow 2).add
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.pow 2)
  exact (contDiff_const.sub (Real.smoothTransition.contDiff.comp
    (contDiff_const.mul (hsq.sub contDiff_const)))).smul contDiff_id

lemma sat2D_eq_self {u : Euc2} (hu : ‖u‖ ≤ 21 / 20) : sat2D u = u := by
  unfold sat2D
  have hle : 4 * (‖u‖ ^ 2 - 23 / 20) ≤ 0 := by nlinarith only [hu, norm_nonneg u]
  rw [Real.smoothTransition.zero_of_nonpos hle, sub_zero, one_smul]

lemma norm_sat2D_lt (u : Euc2) : ‖sat2D u‖ < 5 / 4 := by
  unfold sat2D
  rw [norm_smul, Real.norm_eq_abs]
  have h0 := Real.smoothTransition.nonneg (4 * (‖u‖ ^ 2 - 23 / 20))
  have h1 := Real.smoothTransition.le_one (4 * (‖u‖ ^ 2 - 23 / 20))
  rw [abs_of_nonneg (by linarith)]
  by_cases hbig : ‖u‖ ^ 2 ≥ 7 / 5
  · have hge1 : 1 ≤ 4 * (‖u‖ ^ 2 - 23 / 20) := by linarith
    rw [Real.smoothTransition.one_of_one_le hge1]; norm_num
  · push Not at hbig
    have hlt : ‖u‖ < 5 / 4 := by nlinarith only [hbig, norm_nonneg u]
    nlinarith only [hlt, h0, h1, norm_nonneg u]

/-- Global `C^∞` 4D lift `(u, v) ↦ (ψ.toFun (sat2D u), v)` agreeing with `(ψ.toFun u, v)` on `{‖u‖ ≤ 21/20}`! -/
def lift4DGlob (ψ : DiscAuto2D) (z : Euc4) : Euc4 :=
  euc2ProdToEuc4 (ψ.toFun (sat2D (euc4ToEuc2Prod z).1), (euc4ToEuc2Prod z).2)

lemma contDiff_lift4DGlob (ψ : DiscAuto2D) : ContDiff ℝ ∞ ψ.lift4DGlob := by
  unfold lift4DGlob
  have hopen : IsOpen {x : Euc2 | ‖x‖ < 5 / 4} := isOpen_lt continuous_norm continuous_const
  have h1 : ContDiff ℝ ∞ (fun z : Euc4 => ψ.toFun (sat2D (euc4ToEuc2Prod z).1)) := by
    rw [contDiff_iff_contDiffAt]
    intro z
    exact (ψ.contDiffOn_toFun.contDiffAt (hopen.mem_nhds (norm_sat2D_lt _))).comp z
      (contDiff_sat2D.comp euc4FstCLM.contDiff).contDiffAt
  exact euc2ProdToEuc4CLM.contDiff.comp (h1.prodMk euc4SndCLM.contDiff)

lemma lift4DGlob_eq_on_disc (ψ : DiscAuto2D) {z : Euc4} (hz : ‖(euc4ToEuc2Prod z).1‖ ≤ 21 / 20) :
    ψ.lift4DGlob z = euc2ProdToEuc4 (ψ.toFun (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2) := by
  unfold lift4DGlob; rw [sat2D_eq_self hz]

lemma lift4DGlob_bijective_fderiv (ψ : DiscAuto2D) {z : Euc4} (hz : ‖(euc4ToEuc2Prod z).1‖ ≤ 1) :
    Function.Bijective (fderiv ℝ ψ.lift4DGlob z) := by
  let gInv : Euc4 → Euc4 := fun w => euc2ProdToEuc4 (ψ.invFun (euc4ToEuc2Prod w).1, (euc4ToEuc2Prod w).2)
  have hopen4 : IsOpen {w : Euc4 | ‖(euc4ToEuc2Prod w).1‖ < 5 / 4} :=
    (isOpen_lt continuous_norm continuous_const).preimage euc4FstCLM.continuous
  have hopen2 : IsOpen {x : Euc2 | ‖x‖ < 5 / 4} := isOpen_lt continuous_norm continuous_const
  have hopen_sat : IsOpen {w : Euc4 | ‖(euc4ToEuc2Prod w).1‖ < 21 / 20} :=
    (isOpen_lt continuous_norm continuous_const).preimage euc4FstCLM.continuous
  have hz_sat : ‖(euc4ToEuc2Prod z).1‖ < 21 / 20 := by linarith
  have hfz_lt : ‖(euc4ToEuc2Prod (ψ.lift4DGlob z)).1‖ < 5 / 4 := by
    rw [ψ.lift4DGlob_eq_on_disc (by linarith), euc4ToEuc2Prod_euc2ProdToEuc4]
    linarith [(ψ.norm_le_one_iff _ (by linarith)).mpr hz]
  have h1 : DifferentiableAt ℝ ψ.lift4DGlob z := (ψ.contDiff_lift4DGlob.differentiable (by simp)) z
  have h2 : DifferentiableAt ℝ gInv (ψ.lift4DGlob z) := by
    have hcd : ContDiffAt ℝ ∞ gInv (ψ.lift4DGlob z) :=
      euc2ProdToEuc4CLM.contDiff.contDiffAt.comp (ψ.lift4DGlob z)
        (((ψ.contDiffOn_invFun.contDiffAt (hopen2.mem_nhds hfz_lt)).comp (ψ.lift4DGlob z)
          euc4FstCLM.contDiff.contDiffAt).prodMk euc4SndCLM.contDiff.contDiffAt)
    exact hcd.differentiableAt (by simp)
  have hcomp : fderiv ℝ gInv (ψ.lift4DGlob z) ∘L fderiv ℝ ψ.lift4DGlob z = ContinuousLinearMap.id ℝ Euc4 := by
    rw [← fderiv_comp z h2 h1]
    have hev : (gInv ∘ ψ.lift4DGlob) =ᶠ[𝓝 z] id :=
      Filter.eventually_of_mem (hopen_sat.mem_nhds hz_sat) fun w hw => by
        change euc2ProdToEuc4 (ψ.invFun (euc4ToEuc2Prod (ψ.lift4DGlob w)).1, (euc4ToEuc2Prod (ψ.lift4DGlob w)).2) = w
        rw [ψ.lift4DGlob_eq_on_disc hw.le, euc4ToEuc2Prod_euc2ProdToEuc4,
          ψ.left_inv _ (by linarith [show ‖(euc4ToEuc2Prod w).1‖ < 21 / 20 from hw]),
          euc2ProdToEuc4_euc4ToEuc2Prod]
    rw [hev.fderiv_eq, fderiv_id]
  have hinj : Function.Injective (fderiv ℝ ψ.lift4DGlob z) := fun x y hxy => by
    have hx := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L x) hcomp
    have hy := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L y) hcomp
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at hx hy
    rw [← hx, hxy, hy]
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩

/-- Induced attaching-region coordinate reparametrization `(u, v) ↦ (ψ.toFun u, v)`. -/
def attachingCoord (ψ : DiscAuto2D) (p : attachingRegion) : attachingRegion :=
  ⟨(⟨ψ.toFun p.1.1.1, mem_closedBall_zero_iff.mpr ((ψ.norm_le_one_iff _ (by linarith [mem_closedBall_zero_iff.mp p.1.1.2])).mpr (mem_closedBall_zero_iff.mp p.1.1.2))⟩, p.1.2),
    mem_sphere_zero_iff_norm.mpr (ψ.norm_eq_one_of (mem_sphere_zero_iff_norm.mp p.2))⟩

lemma isEmbedding_attachingCoord (ψ : DiscAuto2D) : Topology.IsEmbedding ψ.attachingCoord := by
  have hopen : IsOpen {x : Euc2 | ‖x‖ < 5 / 4} := isOpen_lt continuous_norm continuous_const
  have hcont_u : Continuous (fun p : attachingRegion => ψ.toFun p.1.1.1) := by
    refine ContinuousOn.comp_continuous ψ.contDiffOn_toFun.continuousOn
      (continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)) fun p => ?_
    change ‖(p.1.1 : Euc2)‖ < 5 / 4
    linarith [mem_closedBall_zero_iff.mp p.1.1.2]
  have hcont : Continuous ψ.attachingCoord :=
    ((hcont_u.subtype_mk _).prodMk (continuous_snd.comp continuous_subtype_val)).subtype_mk _
  have : CompactSpace attachingRegion := by
    have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
    have hcl : IsClosed attachingRegion :=
      (isCompact_sphere (0 : Euc2) 1).isClosed.preimage (continuous_subtype_val.comp continuous_fst)
    exact isCompact_iff_compactSpace.mp hcl.isCompact
  have hinj : Function.Injective ψ.attachingCoord := fun p₁ p₂ h => by
    have h1 : ψ.toFun p₁.1.1.1 = ψ.toFun p₂.1.1.1 := by simpa [attachingCoord] using congrArg (fun q : attachingRegion => (q.1.1 : Euc2)) h
    have h2 : p₁.1.2 = p₂.1.2 := by simpa [attachingCoord] using congrArg (fun q : attachingRegion => q.1.2) h
    have hu : p₁.1.1.1 = p₂.1.1.1 := by
      have := congrArg ψ.invFun h1
      rwa [ψ.left_inv _ (by linarith [mem_closedBall_zero_iff.mp p₁.1.1.2]),
        ψ.left_inv _ (by linarith [mem_closedBall_zero_iff.mp p₂.1.1.2])] at this
    exact Subtype.ext (Prod.ext (Subtype.ext hu) h2)
  exact (hcont.isClosedEmbedding hinj).isEmbedding

lemma attachingCoord_surjective (ψ : DiscAuto2D) : Function.Surjective ψ.attachingCoord := fun q => by
  have hq1 : ‖(q.1.1 : Euc2)‖ = 1 := mem_sphere_zero_iff_norm.mp q.2
  let u : Euc2 := ψ.invFun q.1.1.1
  have hu_le : ‖u‖ ≤ 1 := ψ.inv_norm_le_one q.1.1.1 hq1.le
  have hfu : ψ.toFun u = q.1.1.1 := ψ.right_inv _ (by linarith)
  have hu1 : ‖u‖ = 1 := by
    by_contra hne
    have hlt : ‖u‖ < 1 := lt_of_le_of_ne hu_le hne
    have := (ψ.norm_lt_one_iff u (by linarith)).mpr hlt
    rw [hfu, hq1] at this; exact lt_irrefl 1 this
  refine ⟨⟨(⟨u, mem_closedBall_zero_iff.mpr hu_le⟩, q.1.2), mem_sphere_zero_iff_norm.mpr hu1⟩, ?_⟩
  apply Subtype.ext; apply Prod.ext
  · exact Subtype.ext hfu
  · rfl

end DiscAuto2D

/-- Reparametrized attaching boundary `b.reparamDiscAuto ψ`. -/
def FramedDiskBoundary.reparamDiscAuto
    {M : Type} [MetricSpace M] {K : Set M} (b : FramedDiskBoundary M K) (ψ : DiscAuto2D) :
    FramedDiskBoundary M K where
  map := b.map ∘ ψ.attachingCoord
  isEmbedding := b.isEmbedding.comp ψ.isEmbedding_attachingCoord
  disjoint_obstacle := by
    rw [Set.range_comp]
    exact b.disjoint_obstacle.mono_left (Set.image_subset_range _ _)

lemma FramedDiskBoundary.range_reparamDiscAuto
    {M : Type} [MetricSpace M] {K : Set M} (b : FramedDiskBoundary M K) (ψ : DiscAuto2D) :
    Set.range (b.reparamDiscAuto ψ).map = Set.range b.map := by
  ext y; constructor
  · rintro ⟨p, rfl⟩; exact ⟨ψ.attachingCoord p, rfl⟩
  · rintro ⟨q, rfl⟩
    obtain ⟨p, rfl⟩ := ψ.attachingCoord_surjective q
    exact ⟨p, rfl⟩

/-- Reparametrized `SmoothCap4D` under `ψ : DiscAuto2D`, preserving `range` and `open` cap identically! -/
def SmoothCap4D.reparamDiscAuto
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K} (C : SmoothCap4D b) (ψ : DiscAuto2D) :
    SmoothCap4D (b.reparamDiscAuto ψ) := by
  let fH : StandardHandle → StandardHandle := fun p =>
    (⟨ψ.toFun p.1.1, mem_closedBall_zero_iff.mpr ((ψ.norm_le_one_iff _ (by linarith [mem_closedBall_zero_iff.mp p.1.2])).mpr (mem_closedBall_zero_iff.mp p.1.2))⟩, p.2)
  have hfH_cont : Continuous fH := by
    have h1 : Continuous (fun p : StandardHandle => ψ.toFun p.1.1) :=
      ContinuousOn.comp_continuous ψ.contDiffOn_toFun.continuousOn
        (continuous_subtype_val.comp continuous_fst) fun p => by
          change ‖(p.1 : Euc2)‖ < 5 / 4; linarith [mem_closedBall_zero_iff.mp p.1.2]
    exact (h1.subtype_mk _).prodMk continuous_snd
  have hfH_inj : Function.Injective fH := fun p₁ p₂ h => by
    have h1 : ψ.toFun p₁.1.1 = ψ.toFun p₂.1.1 := by simpa [fH] using congrArg (fun q : StandardHandle => (q.1 : Euc2)) h
    have h2 : p₁.2 = p₂.2 := by simpa [fH] using congrArg Prod.snd h
    have hu : p₁.1.1 = p₂.1.1 := by
      have := congrArg ψ.invFun h1
      rwa [ψ.left_inv _ (by linarith [mem_closedBall_zero_iff.mp p₁.1.2]),
        ψ.left_inv _ (by linarith [mem_closedBall_zero_iff.mp p₂.1.2])] at this
    exact Prod.ext (Subtype.ext hu) h2
  exact
    { disc :=
        { framing := C.disc.framing.comp ⟨fH, hfH_cont⟩
          agrees_boundary := fun p => C.disc.agrees_boundary (ψ.attachingCoord p)
          disjoint_K := C.disc.disjoint_K.mono_left (by rintro _ ⟨p, rfl⟩; exact ⟨fH p, rfl⟩)
          locally_injective := fun p => by
            obtain ⟨U, hU, hinj⟩ := C.disc.locally_injective (fH p)
            exact ⟨fH ⁻¹' U, hfH_cont.continuousAt.preimage_mem_nhds hU,
              fun x hx y hy hxy => hfH_inj (hinj hx hy hxy)⟩
          extMap := C.disc.extMap ∘ ψ.lift4DGlob
          contMDiff_extMap := C.disc.contMDiff_extMap.comp ψ.contDiff_lift4DGlob.contMDiff
          extMap_eq := fun p => by
            change C.disc.extMap (ψ.lift4DGlob (handleToEuc4 p)) = C.disc.framing (fH p)
            have hEq : ψ.lift4DGlob (handleToEuc4 p) = handleToEuc4 (fH p) := by
              rw [ψ.lift4DGlob_eq_on_disc (by simp [handleToEuc4]; linarith [mem_closedBall_zero_iff.mp p.1.2])]
              simp [handleToEuc4, fH]
            rw [hEq, C.disc.extMap_eq (fH p)] }
      bij_fderiv := fun p => by
        have hEq : ψ.lift4DGlob (handleToEuc4 p) = handleToEuc4 (fH p) := by
          rw [ψ.lift4DGlob_eq_on_disc (by simp [handleToEuc4]; linarith [mem_closedBall_zero_iff.mp p.1.2])]
          simp [handleToEuc4, fH]
        have h1 : DifferentiableAt ℝ (chartAt Euc4 (C.disc.extMap (handleToEuc4 (fH p))) ∘ C.disc.extMap) (handleToEuc4 (fH p)) := by
          have hcd := C.disc.contMDiff_extMap (handleToEuc4 (fH p))
          have hch := (contMDiffAt_iff.mp hcd).2
          simpa [modelWithCornersSelf_coe, Function.comp_def] using
            (hch.differentiableWithinAt (by simp)).differentiableAt (by simp [modelWithCornersSelf_coe])
        have h2 : DifferentiableAt ℝ ψ.lift4DGlob (handleToEuc4 p) := (ψ.contDiff_lift4DGlob.differentiable (by simp)) _
        change Function.Bijective (fderiv ℝ ((chartAt Euc4 (C.disc.extMap (ψ.lift4DGlob (handleToEuc4 p))) ∘ C.disc.extMap) ∘ ψ.lift4DGlob) (handleToEuc4 p))
        rw [hEq, fderiv_comp (handleToEuc4 p) (by rwa [hEq]) h2, hEq]
        exact (C.bij_fderiv (fH p)).comp (ψ.lift4DGlob_bijective_fderiv (by simp [handleToEuc4]; exact mem_closedBall_zero_iff.mp p.1.2))
      open_disj_bdy := by
        rw [FramedDiskBoundary.range_reparamDiscAuto]
        refine C.open_disj_bdy.mono_left ?_
        rintro _ ⟨p, hp, rfl⟩
        refine ⟨fH p, ?_, rfl⟩
        change ψ.toFun p.1.1 ∈ OpenD2
        rw [OpenD2, Metric.mem_ball, dist_zero_right]
        exact (ψ.norm_lt_one_iff p.1.1 (by linarith [mem_ball_zero_iff.mp hp])).mpr (mem_ball_zero_iff.mp hp) }

lemma SmoothCap4D.reparamDiscAuto_range_eq
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K} (C : SmoothCap4D b) (ψ : DiscAuto2D) :
    Set.range (C.reparamDiscAuto ψ).disc.framing = Set.range C.disc.framing := by
  ext y; constructor
  · rintro ⟨p, rfl⟩
    exact ⟨(⟨ψ.toFun p.1.1, mem_closedBall_zero_iff.mpr ((ψ.norm_le_one_iff _ (by linarith [mem_closedBall_zero_iff.mp p.1.2])).mpr (mem_closedBall_zero_iff.mp p.1.2))⟩, p.2), rfl⟩
  · rintro ⟨q, rfl⟩
    let p : StandardHandle := (⟨ψ.invFun q.1.1, mem_closedBall_zero_iff.mpr (ψ.inv_norm_le_one q.1.1 (mem_closedBall_zero_iff.mp q.1.2))⟩, q.2)
    refine ⟨p, ?_⟩
    change C.disc.framing (⟨ψ.toFun (ψ.invFun q.1.1), _⟩, q.2) = C.disc.framing q
    congr 1; apply Prod.ext
    · exact Subtype.ext (ψ.right_inv q.1.1 (by linarith [mem_closedBall_zero_iff.mp q.1.2]))
    · rfl

lemma SmoothCap4D.reparamDiscAuto_open_eq
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K} (C : SmoothCap4D b) (ψ : DiscAuto2D) :
    (C.reparamDiscAuto ψ).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} =
      C.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} := by
  ext y; constructor
  · rintro ⟨p, hp, rfl⟩
    refine ⟨(⟨ψ.toFun p.1.1, mem_closedBall_zero_iff.mpr ((ψ.norm_le_one_iff _ (by linarith [mem_closedBall_zero_iff.mp p.1.2])).mpr (mem_closedBall_zero_iff.mp p.1.2))⟩, p.2), ?_, rfl⟩
    change ψ.toFun p.1.1 ∈ OpenD2
    rw [OpenD2, Metric.mem_ball, dist_zero_right]
    exact (ψ.norm_lt_one_iff p.1.1 (by linarith [mem_ball_zero_iff.mp hp])).mpr (mem_ball_zero_iff.mp hp)
  · rintro ⟨q, hq, rfl⟩
    have hq_lt : ‖(q.1 : Euc2)‖ < 1 := mem_ball_zero_iff.mp hq
    let u : Euc2 := ψ.invFun q.1.1
    have hu_le : ‖u‖ ≤ 1 := ψ.inv_norm_le_one q.1.1 hq_lt.le
    have hfu : ψ.toFun u = q.1.1 := ψ.right_inv q.1.1 (by linarith)
    have hu_lt : ‖u‖ < 1 := (ψ.norm_lt_one_iff u (by linarith)).mp (hfu.symm ▸ hq_lt)
    let p : StandardHandle := (⟨u, mem_closedBall_zero_iff.mpr hu_le⟩, q.2)
    refine ⟨p, mem_ball_zero_iff.mpr hu_lt, ?_⟩
    change C.disc.framing (⟨ψ.toFun u, _⟩, q.2) = C.disc.framing q
    congr 1; apply Prod.ext; · exact Subtype.ext hfu
    · rfl

set_option maxHeartbeats 800000 in
/-- Reparametrized `SmoothModelSurfaceStage4D` under `ψ : DiscAuto2D` via `ofMultiPuncturedBase`:
leaves `thickening`, `genus`, and all `basisA`/`basisB` maps IDENTICAL! -/
def SmoothModelSurfaceStage4D.reparamDiscAuto
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K} (S : SmoothModelSurfaceStage4D b) (ψ : DiscAuto2D) :
    { S' : SmoothModelSurfaceStage4D (b.reparamDiscAuto ψ) //
      ∃ hG : S'.toThickened.genus = S.toThickened.genus,
        S'.toThickened.thickening = S.toThickened.thickening ∧
        (∀ (j : Fin S.toThickened.genus) (p : attachingRegion),
          (S'.toThickened.basisA (j.cast hG.symm)).map p = (S.toThickened.basisA j).map p) ∧
        (∀ (j : Fin S.toThickened.genus) (p : attachingRegion),
          (S'.toThickened.basisB (j.cast hG.symm)).map p = (S.toThickened.basisB j).map p) } := by
  classical
  let g := S.toThickened.genus
  have hg : 1 ≤ g := S.genus_pos
  have hpre : ∀ j : Fin g, ∃ (c' : Euc2) (r' : ℝ), 0 < r' ∧ ‖c'‖ + r' < 1 ∧
      ∀ u : Euc2, ‖u‖ ≤ 1 →
        (‖ψ.toFun u - punctureCenter g j‖ < punctureRadius g ↔ ‖u - c'‖ < r') ∧
        (‖ψ.toFun u - punctureCenter g j‖ = punctureRadius g ↔ ‖u - c'‖ = r') := fun j =>
    ψ.preimage_ball (punctureRadius_pos hg) (punctureCenter_norm_add_radius_lt_quarter hg j)
  let c' : Fin g → Euc2 := fun j => (hpre j).choose
  let r' : Fin g → ℝ := fun j => (hpre j).choose_spec.choose
  have hr'0 : ∀ j, 0 < r' j := fun j => (hpre j).choose_spec.choose_spec.1
  have hc'_in : ∀ j, ‖c' j‖ + r' j < 1 := fun j => (hpre j).choose_spec.choose_spec.2.1
  have hc'_iff : ∀ (j : Fin g) (u : Euc2), ‖u‖ ≤ 1 →
      (‖ψ.toFun u - punctureCenter g j‖ < punctureRadius g ↔ ‖u - c' j‖ < r' j) ∧
      (‖ψ.toFun u - punctureCenter g j‖ = punctureRadius g ↔ ‖u - c' j‖ = r' j) :=
    fun j => (hpre j).choose_spec.choose_spec.2.2
  have hc'_disj : Pairwise fun j₁ j₂ : Fin g => r' j₁ + r' j₂ < ‖c' j₁ - c' j₂‖ := fun j₁ j₂ hne => by
    by_contra hle; push Not at hle
    have hc_ne : c' j₁ ≠ c' j₂ := by
      intro hEq
      have h0 := (hc'_iff j₁ (c' j₁) (by linarith [hc'_in j₁, hr'0 j₁])).1.mpr (by simp [hr'0 j₁])
      have h1 := (hc'_iff j₂ (c' j₁) (by linarith [hc'_in j₁, hr'0 j₁])).1.mpr (by rw [hEq]; simp [hr'0 j₂])
      have hsep := punctureCenter_sep hg hne
      have htri : ‖punctureCenter g j₁ - punctureCenter g j₂‖ ≤
          ‖ψ.toFun (c' j₁) - punctureCenter g j₁‖ + ‖ψ.toFun (c' j₁) - punctureCenter g j₂‖ := by
        rw [show punctureCenter g j₁ - punctureCenter g j₂ =
          (ψ.toFun (c' j₁) - punctureCenter g j₂) - (ψ.toFun (c' j₁) - punctureCenter g j₁) by abel]
        exact (norm_sub_le _ _).trans (by rw [add_comm])
      have hrad : punctureRadius g = 1 / (16 * (g : ℝ)) := rfl
      have hpos : (0 : ℝ) < 1 / (16 * (g : ℝ)) := by positivity
      rw [hrad] at hsep h0 h1; linarith
    let t : ℝ := r' j₁ / (r' j₁ + r' j₂)
    have ht0 : 0 ≤ t := div_nonneg (hr'0 j₁).le (by linarith [hr'0 j₁, hr'0 j₂])
    have ht1 : t ≤ 1 := (div_le_one (by linarith [hr'0 j₁, hr'0 j₂])).mpr (by linarith [hr'0 j₂])
    let w : Euc2 := (1 - t) • c' j₁ + t • c' j₂
    have hw_le1 : ‖w‖ ≤ 1 := by
      dsimp only [w]
      calc ‖(1 - t) • c' j₁ + t • c' j₂‖
          ≤ ‖(1 - t) • c' j₁‖ + ‖t • c' j₂‖ := norm_add_le _ _
        _ = (1 - t) * ‖c' j₁‖ + t * ‖c' j₂‖ := by
            rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by linarith), abs_of_nonneg ht0]
        _ ≤ (1 - t) * 1 + t * 1 := by nlinarith only [hc'_in j₁, hc'_in j₂, hr'0 j₁, hr'0 j₂, ht0, ht1]
        _ = 1 := by ring
    have hw1 : ‖w - c' j₁‖ ≤ r' j₁ := by
      have hEq : w - c' j₁ = t • (c' j₂ - c' j₁) := by dsimp [w]; module
      rw [hEq, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht0, norm_sub_rev]
      dsimp only [t]; rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith [hr'0 j₁, hr'0 j₂])]
      nlinarith only [hle, hr'0 j₁]
    have hw2 : ‖w - c' j₂‖ ≤ r' j₂ := by
      have hEq : w - c' j₂ = (1 - t) • (c' j₁ - c' j₂) := by dsimp [w]; module
      rw [hEq, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
      have h1mt : 1 - t = r' j₂ / (r' j₁ + r' j₂) := by
        dsimp [t]; rw [one_sub_div (by linarith [hr'0 j₁, hr'0 j₂])]; ring
      rw [h1mt, div_mul_eq_mul_div, div_le_iff₀ (by linarith [hr'0 j₁, hr'0 j₂])]
      nlinarith only [hle, hr'0 j₂]
    have hψ1 : ‖ψ.toFun w - punctureCenter g j₁‖ ≤ punctureRadius g := by
      rcases lt_or_eq_of_le hw1 with hlt | heq
      · exact ((hc'_iff j₁ w hw_le1).1.mpr hlt).le
      · exact ((hc'_iff j₁ w hw_le1).2.mpr heq).le
    have hψ2 : ‖ψ.toFun w - punctureCenter g j₂‖ ≤ punctureRadius g := by
      rcases lt_or_eq_of_le hw2 with hlt | heq
      · exact ((hc'_iff j₂ w hw_le1).1.mpr hlt).le
      · exact ((hc'_iff j₂ w hw_le1).2.mpr heq).le
    have hsep := punctureCenter_sep hg hne
    have htri : ‖punctureCenter g j₁ - punctureCenter g j₂‖ ≤
        ‖ψ.toFun w - punctureCenter g j₁‖ + ‖ψ.toFun w - punctureCenter g j₂‖ := by
      rw [show punctureCenter g j₁ - punctureCenter g j₂ =
        (ψ.toFun w - punctureCenter g j₂) - (ψ.toFun w - punctureCenter g j₁) by abel]
      exact (norm_sub_le _ _).trans (by rw [add_comm])
    have hrad : punctureRadius g = 1 / (16 * (g : ℝ)) := rfl
    have hpos : (0 : ℝ) < 1 / (16 * (g : ℝ)) := by positivity
    rw [hrad] at hsep hψ1 hψ2; linarith
  let UF : Set Euc4 :=
    {z : Euc4 | ‖(euc4ToEuc2Prod z).1‖ < 21 / 20} ∩
      ψ.lift4DGlob ⁻¹' (S.baseOpenDom ∩ {w : Euc4 | ‖(euc4ToEuc2Prod w).1‖ < 5 / 4})
  have hUF_open : IsOpen UF :=
    ((isOpen_lt continuous_norm continuous_const).preimage euc4FstCLM.continuous).inter
      ((S.isOpen_baseOpenDom.inter ((isOpen_lt continuous_norm continuous_const).preimage euc4FstCLM.continuous)).preimage
        ψ.contDiff_lift4DGlob.continuous)
  let F : Euc4 → M := S.baseMap ∘ ψ.lift4DGlob
  have hF_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F UF :=
    S.contMDiffOn_baseMap.comp ψ.contDiff_lift4DGlob.contMDiff.contMDiffOn fun _ hz => hz.2.1
  have hF_bij : ∀ x ∈ UF, Function.Bijective (fderiv ℝ (chartAt Euc4 (F x) ∘ F) x) := fun x hx => by
    have h1 : DifferentiableAt ℝ (chartAt Euc4 (S.baseMap (ψ.lift4DGlob x)) ∘ S.baseMap) (ψ.lift4DGlob x) := by
      have hcd := S.contMDiffOn_baseMap.contMDiffAt (S.isOpen_baseOpenDom.mem_nhds hx.2.1)
      have hch := (contMDiffAt_iff.mp hcd).2
      simpa [modelWithCornersSelf_coe, Function.comp_def] using
        (hch.differentiableWithinAt (by simp)).differentiableAt (by simp [modelWithCornersSelf_coe])
    have h2 : DifferentiableAt ℝ ψ.lift4DGlob x := (ψ.contDiff_lift4DGlob.differentiable (by simp)) x
    have hψ_bij : Function.Bijective (fderiv ℝ ψ.lift4DGlob x) := by
      let gInv : Euc4 → Euc4 := fun w => euc2ProdToEuc4 (ψ.invFun (euc4ToEuc2Prod w).1, (euc4ToEuc2Prod w).2)
      have hopen_sat : IsOpen {w : Euc4 | ‖(euc4ToEuc2Prod w).1‖ < 21 / 20} :=
        (isOpen_lt continuous_norm continuous_const).preimage euc4FstCLM.continuous
      have hopen2 : IsOpen {u : Euc2 | ‖u‖ < 5 / 4} := isOpen_lt continuous_norm continuous_const
      have h2Inv : DifferentiableAt ℝ gInv (ψ.lift4DGlob x) := by
        have hcd : ContDiffAt ℝ ∞ gInv (ψ.lift4DGlob x) :=
          euc2ProdToEuc4CLM.contDiff.contDiffAt.comp (ψ.lift4DGlob x)
            (((ψ.contDiffOn_invFun.contDiffAt (hopen2.mem_nhds hx.2.2)).comp (ψ.lift4DGlob x)
              euc4FstCLM.contDiff.contDiffAt).prodMk euc4SndCLM.contDiff.contDiffAt)
        exact hcd.differentiableAt (by simp)
      have hcomp : fderiv ℝ gInv (ψ.lift4DGlob x) ∘L fderiv ℝ ψ.lift4DGlob x = ContinuousLinearMap.id ℝ Euc4 := by
        rw [← fderiv_comp x h2Inv h2]
        have hev : (gInv ∘ ψ.lift4DGlob) =ᶠ[𝓝 x] id :=
          Filter.eventually_of_mem (hopen_sat.mem_nhds hx.1) fun w hw => by
            change euc2ProdToEuc4 (ψ.invFun (euc4ToEuc2Prod (ψ.lift4DGlob w)).1, (euc4ToEuc2Prod (ψ.lift4DGlob w)).2) = w
            rw [ψ.lift4DGlob_eq_on_disc hw.le, euc4ToEuc2Prod_euc2ProdToEuc4, ψ.left_inv _ (by linarith [show ‖(euc4ToEuc2Prod w).1‖ < 21 / 20 from hw]),
              euc2ProdToEuc4_euc4ToEuc2Prod]
        rw [hev.fderiv_eq, fderiv_id]
      have hinj : Function.Injective (fderiv ℝ ψ.lift4DGlob x) := fun v₁ v₂ hv => by
        have ha := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L v₁) hcomp
        have hb := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L v₂) hcomp
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at ha hb
        rw [← ha, hv, hb]
      exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
    change Function.Bijective (fderiv ℝ ((chartAt Euc4 (S.baseMap (ψ.lift4DGlob x)) ∘ S.baseMap) ∘ ψ.lift4DGlob) x)
    rw [fderiv_comp x h1 h2]
    exact (S.bij_fderiv_baseMap (ψ.lift4DGlob x) hx.2.1).comp hψ_bij
  let puncSrc : Set StandardHandle := {p : StandardHandle | ∀ j : Fin g, r' j ≤ ‖(p.1 : Euc2) - c' j‖}
  have hlift_punc_img : ψ.lift4DGlob '' (handleToEuc4 '' puncSrc) =
      handleToEuc4 '' puncturedDiscBase g hg := by
    ext y; constructor
    · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
      have hp1 : ‖(p.1 : Euc2)‖ ≤ 1 := mem_closedBall_zero_iff.mp p.1.2
      rw [ψ.lift4DGlob_eq_on_disc (by simp [handleToEuc4]; linarith)]
      let q : StandardHandle := (⟨ψ.toFun p.1.1, mem_closedBall_zero_iff.mpr ((ψ.norm_le_one_iff _ (by linarith)).mpr hp1)⟩, p.2)
      refine ⟨q, fun j => not_lt.mp fun hlt => not_lt.mpr (hp j) ((hc'_iff j p.1.1 hp1).1.mp hlt), by simp [handleToEuc4, q]⟩
    · rintro ⟨q, hq, rfl⟩
      have hq1 : ‖(q.1 : Euc2)‖ ≤ 1 := mem_closedBall_zero_iff.mp q.1.2
      let u : Euc2 := ψ.invFun q.1.1
      have hu1 : ‖u‖ ≤ 1 := ψ.inv_norm_le_one q.1.1 hq1
      have hfu : ψ.toFun u = q.1.1 := ψ.right_inv q.1.1 (by linarith)
      let p : StandardHandle := (⟨u, mem_closedBall_zero_iff.mpr hu1⟩, q.2)
      refine ⟨handleToEuc4 p, ⟨p, fun j => not_lt.mp fun hlt => not_lt.mpr (hq j) (hfu ▸ (hc'_iff j u hu1).1.mpr hlt), rfl⟩, ?_⟩
      rw [ψ.lift4DGlob_eq_on_disc (by simp [handleToEuc4, p]; linarith)]
      simp [handleToEuc4, p, hfu]
  have hF_dom : handleToEuc4 '' puncSrc ⊆ UF := fun z hz => by
    rcases hz with ⟨p, hp, rfl⟩
    have hp1 : ‖(p.1 : Euc2)‖ ≤ 1 := mem_closedBall_zero_iff.mp p.1.2
    refine ⟨by simp [handleToEuc4]; linarith, S.base_subset_dom (hlift_punc_img ▸ ⟨handleToEuc4 p, ⟨p, hp, rfl⟩, rfl⟩), ?_⟩
    show ‖(euc4ToEuc2Prod (ψ.lift4DGlob (handleToEuc4 p))).1‖ < 5 / 4
    rw [ψ.lift4DGlob_eq_on_disc (by simp [handleToEuc4]; linarith), euc4ToEuc2Prod_euc2ProdToEuc4]
    simp only [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]
    linarith [(ψ.norm_le_one_iff _ (by linarith)).mpr hp1]
  have hF_inj : Set.InjOn F (handleToEuc4 '' puncSrc) := fun z₁ hz₁ z₂ hz₂ hEq => by
    have h1 := S.injOn_base (hlift_punc_img ▸ ⟨z₁, hz₁, rfl⟩) (hlift_punc_img ▸ ⟨z₂, hz₂, rfl⟩) hEq
    rcases hz₁ with ⟨p₁, -, rfl⟩; rcases hz₂ with ⟨p₂, -, rfl⟩
    have hp₁1 : ‖(p₁.1 : Euc2)‖ ≤ 1 := mem_closedBall_zero_iff.mp p₁.1.2
    have hp₂1 : ‖(p₂.1 : Euc2)‖ ≤ 1 := mem_closedBall_zero_iff.mp p₂.1.2
    rw [ψ.lift4DGlob_eq_on_disc (by simp [handleToEuc4]; linarith),
        ψ.lift4DGlob_eq_on_disc (by simp [handleToEuc4]; linarith)] at h1
    have hfst := congrArg (fun w => (euc4ToEuc2Prod w).1) h1
    have hsnd := congrArg (fun w => (euc4ToEuc2Prod w).2) h1
    simp only [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] at hfst hsnd
    have hu : (p₁.1 : Euc2) = p₂.1.1 := by
      have := congrArg ψ.invFun hfst
      rwa [ψ.left_inv _ (by linarith), ψ.left_inv _ (by linarith)] at this
    exact congrArg handleToEuc4 (Prod.ext (Subtype.ext hu) (Subtype.ext hsnd))
  have hF_img_eq : F '' (handleToEuc4 '' puncSrc) =
      S.baseMap '' (handleToEuc4 '' puncturedDiscBase g hg) := by
    change (S.baseMap ∘ ψ.lift4DGlob) '' _ = _; rw [Set.image_comp, hlift_punc_img]
  have hF_K : Disjoint (F '' (handleToEuc4 '' puncSrc)) K := by
    rw [hF_img_eq]
    exact S.toThickened.disjoint_K.mono_left (by rw [S.thickening_eq]; exact subset_union_left)
  have hF_b : ∀ p : attachingRegion, F (handleToEuc4 p.1) = (b.reparamDiscAuto ψ).map p := fun p => by
    change S.baseMap (ψ.lift4DGlob (handleToEuc4 p.1)) = b.map (ψ.attachingCoord p)
    have hp1 : ‖(p.1.1 : Euc2)‖ ≤ 1 := mem_closedBall_zero_iff.mp p.1.1.2
    rw [ψ.lift4DGlob_eq_on_disc (by simp [handleToEuc4]; linarith)]
    simp only [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]
    exact S.agrees_b (ψ.attachingCoord p)
  have hlift_seam_img : ∀ j : Fin g,
      ψ.lift4DGlob '' (handleToEuc4 '' {p : StandardHandle | ‖(p.1 : Euc2) - c' j‖ = r' j}) =
        handleToEuc4 '' punctureSeam g j := fun j => by
    ext y; constructor
    · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
      have hp1 : ‖(p.1 : Euc2)‖ ≤ 1 := mem_closedBall_zero_iff.mp p.1.2
      rw [ψ.lift4DGlob_eq_on_disc (by simp [handleToEuc4]; linarith)]
      let q : StandardHandle := (⟨ψ.toFun p.1.1, mem_closedBall_zero_iff.mpr ((ψ.norm_le_one_iff _ (by linarith)).mpr hp1)⟩, p.2)
      exact ⟨q, (hc'_iff j p.1.1 hp1).2.mpr hp, by simp [handleToEuc4, q]⟩
    · rintro ⟨q, hq, rfl⟩
      have hq1 : ‖(q.1 : Euc2)‖ ≤ 1 := mem_closedBall_zero_iff.mp q.1.2
      let u : Euc2 := ψ.invFun q.1.1
      have hu1 : ‖u‖ ≤ 1 := ψ.inv_norm_le_one q.1.1 hq1
      have hfu : ψ.toFun u = q.1.1 := ψ.right_inv q.1.1 (by linarith)
      let p : StandardHandle := (⟨u, mem_closedBall_zero_iff.mpr hu1⟩, q.2)
      refine ⟨handleToEuc4 p, ⟨p, (hc'_iff j u hu1).2.mp (hfu.symm ▸ hq), rfl⟩, ?_⟩
      rw [ψ.lift4DGlob_eq_on_disc (by simp [handleToEuc4, p]; linarith)]
      simp [handleToEuc4, p, hfu]
  -- Induced circle homeomorphism `rotSeam j : BoundaryS1 ≃ₜ BoundaryS1` matching `ψ` on puncture circle `j`:
  have hrotSeam : ∀ j : Fin g, ∃ e : BoundaryS1 ≃ₜ BoundaryS1,
      ∀ θ : BoundaryS1,
        punctureCenter g j + punctureRadius g • (e θ : Euc2) = ψ.toFun (c' j + r' j • θ.1) := fun j => by
    let f : BoundaryS1 → BoundaryS1 := fun θ =>
      have hu_le : ‖c' j + r' j • θ.1‖ ≤ 1 := by
        calc ‖c' j + r' j • θ.1‖ ≤ ‖c' j‖ + ‖r' j • θ.1‖ := norm_add_le _ _
          _ = ‖c' j‖ + r' j := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hr'0 j), mem_sphere_zero_iff_norm.mp θ.2, mul_one]
          _ ≤ 1 := (hc'_in j).le
      have hdist : ‖ψ.toFun (c' j + r' j • θ.1) - punctureCenter g j‖ = punctureRadius g :=
        (hc'_iff j _ hu_le).2.mpr (by
          rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos (hr'0 j), mem_sphere_zero_iff_norm.mp θ.2, mul_one])
      ⟨(punctureRadius g)⁻¹ • (ψ.toFun (c' j + r' j • θ.1) - punctureCenter g j),
        mem_sphere_zero_iff_norm.mpr (by
          rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (punctureRadius_pos hg), hdist,
            inv_mul_cancel₀ (punctureRadius_pos hg).ne'])⟩
    have hf_cont : Continuous f := by
      have harg : Continuous (fun θ : BoundaryS1 => c' j + r' j • (θ : Euc2)) :=
        continuous_const.add ((continuous_subtype_val : Continuous fun θ : BoundaryS1 => (θ : Euc2)).const_smul (r' j))
      have hψc : Continuous (fun θ : BoundaryS1 => ψ.toFun (c' j + r' j • (θ : Euc2))) :=
        ContinuousOn.comp_continuous ψ.contDiffOn_toFun.continuousOn harg fun θ => by
          change ‖c' j + r' j • (θ : Euc2)‖ < 5 / 4
          calc ‖c' j + r' j • (θ : Euc2)‖ ≤ ‖c' j‖ + ‖r' j • (θ : Euc2)‖ := norm_add_le _ _
            _ = ‖c' j‖ + r' j := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hr'0 j), mem_sphere_zero_iff_norm.mp θ.2, mul_one]
            _ < 5 / 4 := by linarith [hc'_in j]
      exact ((hψc.sub continuous_const).const_smul (punctureRadius g)⁻¹).subtype_mk _
    have hf_inj : Function.Injective f := fun θ₁ θ₂ h => by
      have h1 : ψ.toFun (c' j + r' j • θ₁.1) = ψ.toFun (c' j + r' j • θ₂.1) := by
        have hval := congrArg Subtype.val h
        have hsm : ψ.toFun (c' j + r' j • θ₁.1) - punctureCenter g j =
            ψ.toFun (c' j + r' j • θ₂.1) - punctureCenter g j := by
          have := congrArg (punctureRadius g • ·) hval
          simpa [f, smul_smul, mul_inv_cancel₀ (punctureRadius_pos hg).ne'] using this
        exact sub_left_injective hsm
      have hle1 : ‖c' j + r' j • θ₁.1‖ ≤ 1 := by
        calc ‖c' j + r' j • θ₁.1‖ ≤ ‖c' j‖ + ‖r' j • θ₁.1‖ := norm_add_le _ _
          _ = ‖c' j‖ + r' j := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hr'0 j), mem_sphere_zero_iff_norm.mp θ₁.2, mul_one]
          _ ≤ 1 := (hc'_in j).le
      have hle2 : ‖c' j + r' j • θ₂.1‖ ≤ 1 := by
        calc ‖c' j + r' j • θ₂.1‖ ≤ ‖c' j‖ + ‖r' j • θ₂.1‖ := norm_add_le _ _
          _ = ‖c' j‖ + r' j := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hr'0 j), mem_sphere_zero_iff_norm.mp θ₂.2, mul_one]
          _ ≤ 1 := (hc'_in j).le
      have h2 : c' j + r' j • θ₁.1 = c' j + r' j • θ₂.1 := by
        have := congrArg ψ.invFun h1
        rwa [ψ.left_inv _ (by linarith), ψ.left_inv _ (by linarith)] at this
      have h3 : θ₁.1 = θ₂.1 := by
        have := congrArg ((r' j)⁻¹ • ·) (add_left_cancel h2)
        rwa [smul_smul, smul_smul, inv_mul_cancel₀ (hr'0 j).ne', one_smul, one_smul] at this
      exact Subtype.ext h3
    have hf_surj : Function.Surjective f := fun w₀ => by
      let z : Euc2 := punctureCenter g j + punctureRadius g • w₀.1
      have hz1 : ‖z‖ ≤ 1 := by
        have h1 := punctureBall_norm_lt_quarter hg j (show ‖z - punctureCenter g j‖ ≤ punctureRadius g by
          dsimp [z]; rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos (punctureRadius_pos hg),
            mem_sphere_zero_iff_norm.mp w₀.2, mul_one])
        linarith
      let u : Euc2 := ψ.invFun z
      have hu1 : ‖u‖ ≤ 1 := ψ.inv_norm_le_one z hz1
      have hfu : ψ.toFun u = z := ψ.right_inv z (by linarith)
      have hud : ‖u - c' j‖ = r' j := (hc'_iff j u hu1).2.mp (by
        rw [hfu]; dsimp [z]; rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
          abs_of_pos (punctureRadius_pos hg), mem_sphere_zero_iff_norm.mp w₀.2, mul_one])
      let θ : BoundaryS1 := ⟨(r' j)⁻¹ • (u - c' j), mem_sphere_zero_iff_norm.mpr (by
        rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (hr'0 j), hud, inv_mul_cancel₀ (hr'0 j).ne'])⟩
      refine ⟨θ, Subtype.ext ?_⟩
      have harg : c' j + r' j • θ.1 = u := by
        dsimp [θ]; rw [smul_smul, mul_inv_cancel₀ (hr'0 j).ne', one_smul, add_sub_cancel]
      change (punctureRadius g)⁻¹ • (ψ.toFun (c' j + r' j • θ.1) - punctureCenter g j) = w₀.1
      rw [harg, hfu]; dsimp [z]
      rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ (punctureRadius_pos hg).ne', one_smul]
    have : CompactSpace BoundaryS1 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc2) 1)
    refine ⟨(hf_cont.isClosedEmbedding hf_inj).isEmbedding.toHomeomorphOfSurjective hf_surj, fun θ => ?_⟩
    change punctureCenter g j + punctureRadius g • ((punctureRadius g)⁻¹ • (ψ.toFun (c' j + r' j • θ.1) - punctureCenter g j)) = _
    rw [smul_smul, mul_inv_cancel₀ (punctureRadius_pos hg).ne', one_smul, add_sub_cancel]
  let rotSeam : Fin g → (BoundaryS1 ≃ₜ BoundaryS1) := fun j => (hrotSeam j).choose
  have hrotSeam_eq : ∀ (j : Fin g) (θ : BoundaryS1),
      punctureCenter g j + punctureRadius g • (rotSeam j θ : Euc2) = ψ.toFun (c' j + r' j • θ.1) :=
    fun j => (hrotSeam j).choose_spec
  let seamParam' : Fin g → (BoundaryS1 ≃ₜ torusPuncturedBdry) := fun j => (rotSeam j).trans (S.seamParam j)
  have htor_K : ∀ j : Fin g, Disjoint (S.torusMap j '' modelPuncturedTorus4D) K := fun j =>
    S.toThickened.disjoint_K.mono_left (by
      rw [S.thickening_eq]; exact subset_union_of_subset_right (subset_iUnion (fun i => S.torusMap i '' modelPuncturedTorus4D) j) _)
  have hseam_glue : ∀ (j : Fin g) (p : attachingRegion),
      F (handleToEuc4 (⟨c' j + r' j • (p.1.1 : Euc2), by
        rw [mem_closedBall_zero_iff]
        calc ‖c' j + r' j • (p.1.1 : Euc2)‖ ≤ ‖c' j‖ + ‖r' j • (p.1.1 : Euc2)‖ := norm_add_le _ _
          _ = ‖c' j‖ + r' j := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hr'0 j), mem_sphere_zero_iff_norm.mp p.2, mul_one]
          _ ≤ 1 := (hc'_in j).le⟩, p.1.2)) =
      S.torusMap j (torusThickMap
        (seamParam' j ⟨p.1.1.1, p.2⟩).1.1.1
        (seamParam' j ⟨p.1.1.1, p.2⟩).1.2.1
        p.1.2.1) := fun j p => by
    change S.baseMap (ψ.lift4DGlob _) = _
    have hnorm_le : ‖c' j + r' j • (p.1.1 : Euc2)‖ ≤ 1 := by
      calc ‖c' j + r' j • (p.1.1 : Euc2)‖ ≤ ‖c' j‖ + ‖r' j • (p.1.1 : Euc2)‖ := norm_add_le _ _
        _ = ‖c' j‖ + r' j := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hr'0 j), mem_sphere_zero_iff_norm.mp p.2, mul_one]
        _ ≤ 1 := (hc'_in j).le
    rw [ψ.lift4DGlob_eq_on_disc (by simp [handleToEuc4]; linarith)]
    let p' : attachingRegion := ⟨(⟨(rotSeam j ⟨p.1.1.1, p.2⟩).1,
      mem_closedBall_zero_iff.mpr (mem_sphere_zero_iff_norm.mp (rotSeam j ⟨p.1.1.1, p.2⟩).2).le⟩, p.1.2),
      (rotSeam j ⟨p.1.1.1, p.2⟩).2⟩
    have hArg : euc2ProdToEuc4 (ψ.toFun (c' j + r' j • (p.1.1 : Euc2)), p.1.2.1) =
        handleToEuc4 (punctureSeamMap g hg j p') := by
      simp [handleToEuc4, punctureSeamMap, p', hrotSeam_eq j ⟨p.1.1.1, p.2⟩]
    simpa [handleToEuc4, seamParam', p'] using (congrArg S.baseMap hArg).trans (S.seam_glue j p')
  have hbase_inter_torus : ∀ j : Fin g,
      (F '' (handleToEuc4 '' puncSrc)) ∩ (S.torusMap j '' modelPuncturedTorus4D) =
        F '' (handleToEuc4 '' {p : StandardHandle | ‖(p.1 : Euc2) - c' j‖ = r' j}) := fun j => by
    rw [hF_img_eq, S.base_inter_torus j]
    change _ = (S.baseMap ∘ ψ.lift4DGlob) '' _
    rw [Set.image_comp, hlift_seam_img j]
  have hseam_open : ∀ (j : Fin g) (p : StandardHandle),
      ‖(p.1 : Euc2) - c' j‖ = r' j → (p.2 : Euc2) ∈ OpenD2 →
      ∃ W : Set M, IsOpen W ∧ F (handleToEuc4 p) ∈ W ∧
        W ⊆ F '' (handleToEuc4 '' (handleInterior ∩ {q : StandardHandle | ∀ l : Fin g, r' l < ‖(q.1 : Euc2) - c' l‖})) ∪
          (S.torusMap j '' modelPuncturedTorus4DInt) ∪
          F '' (handleToEuc4 '' ({q : StandardHandle | ‖(q.1 : Euc2) - c' j‖ = r' j} ∩ {q : StandardHandle | (q.2 : Euc2) ∈ OpenD2})) := by
    intro j p hp_s hp_v
    let otherTori : Set M := ⋃ l ∈ ({l : Fin g | l ≠ j} : Set (Fin g)), S.torusMap l '' modelPuncturedTorus4D
    have hother_cl : IsClosed otherTori :=
      (Set.toFinite _).isClosed_biUnion fun l _ =>
        (IsCompact.image_of_continuousOn
          (by
            have : CompactSpace BoundaryS1 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc2) 1)
            have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc2) 1)
            have hcl : IsClosed torusPunctured2D :=
              isClosed_le continuous_const
                ((((continuous_subtype_val.comp continuous_fst).sub continuous_const).norm.pow 2).add
                 (((continuous_subtype_val.comp continuous_snd).sub continuous_const).norm.pow 2))
            have hcont : Continuous (fun q : (BoundaryS1 × BoundaryS1) × ClosedD2 =>
                torusThickMap q.1.1.1 q.1.2.1 q.2.1) := by
              unfold torusThickMap
              exact contDiff_euc2ProdToEuc4.continuous.comp
                (((continuous_const.add (continuous_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp
                  (continuous_subtype_val.comp continuous_snd)))).smul
                    (continuous_subtype_val.comp (continuous_fst.comp continuous_fst))).prodMk
                 ((continuous_const.add (continuous_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp
                  (continuous_subtype_val.comp continuous_snd)))).smul
                    (continuous_subtype_val.comp (continuous_snd.comp continuous_fst))))
            exact (hcl.isCompact.prod isCompact_univ).image hcont)
          ((S.contMDiffOn_torusMap l).continuousOn.mono (S.torus_subset_dom l))).isClosed
    let W : Set M := S.toThickened.intSet \ otherTori
    have hW_open : IsOpen W := S.toThickened.isOpen_intSet.sdiff hother_cl
    have hFp_seam : F (handleToEuc4 p) ∈ S.baseMap '' (handleToEuc4 '' (punctureSeam g j ∩ {q | (q.2 : Euc2) ∈ OpenD2})) := by
      have hp1 : ‖(p.1 : Euc2)‖ ≤ 1 := mem_closedBall_zero_iff.mp p.1.2
      let q : StandardHandle := (⟨ψ.toFun p.1.1, mem_closedBall_zero_iff.mpr ((ψ.norm_le_one_iff _ (by linarith)).mpr hp1)⟩, p.2)
      refine ⟨handleToEuc4 q, ⟨q, ⟨(hc'_iff j p.1.1 hp1).2.mpr hp_s, hp_v⟩, rfl⟩, ?_⟩
      change S.baseMap (handleToEuc4 q) = S.baseMap (ψ.lift4DGlob (handleToEuc4 p))
      rw [ψ.lift4DGlob_eq_on_disc (by simp [handleToEuc4]; linarith)]
      simp [handleToEuc4, q]
    have hFp_tor : F (handleToEuc4 p) ∈ S.torusMap j '' modelPuncturedTorus4D := by
      have hmem : F (handleToEuc4 p) ∈ S.baseMap '' (handleToEuc4 '' punctureSeam g j) := by
        rcases hFp_seam with ⟨z, ⟨q, ⟨hq1, -⟩, rfl⟩, hEq⟩
        exact ⟨handleToEuc4 q, ⟨q, hq1, rfl⟩, hEq⟩
      rw [← S.base_inter_torus j] at hmem; exact hmem.2
    have hFp_W : F (handleToEuc4 p) ∈ W := by
      refine ⟨?_, ?_⟩
      · rw [S.intSet_eq]; exact Or.inr (mem_iUnion.mpr ⟨j, hFp_seam⟩)
      · intro hO
        rcases mem_iUnion₂.mp hO with ⟨l, hlj, hl⟩
        exact Set.disjoint_left.mp (S.torus_pw_disjoint hlj) hl hFp_tor
    refine ⟨W, hW_open, hFp_W, ?_⟩
    rintro y ⟨hy_int, hy_notO⟩
    rw [S.intSet_eq] at hy_int
    rcases hy_int with (⟨_, ⟨q, ⟨⟨hq1, hq2⟩, hq3⟩, rfl⟩, rfl⟩ | hyT) | hyS
    · left; left
      have hq_lt : ‖(q.1 : Euc2)‖ < 1 := mem_ball_zero_iff.mp hq1
      let u : Euc2 := ψ.invFun q.1.1
      have hu1 : ‖u‖ ≤ 1 := ψ.inv_norm_le_one q.1.1 hq_lt.le
      have hfu : ψ.toFun u = q.1.1 := ψ.right_inv q.1.1 (by linarith)
      have hu_lt : ‖u‖ < 1 := (ψ.norm_lt_one_iff u (by linarith)).mp (hfu.symm ▸ hq_lt)
      let p' : StandardHandle := (⟨u, mem_closedBall_zero_iff.mpr hu1⟩, q.2)
      refine ⟨handleToEuc4 p', ⟨p', ⟨⟨mem_ball_zero_iff.mpr hu_lt, hq2⟩, fun l => ?_⟩, rfl⟩, ?_⟩
      · by_contra hle; push Not at hle
        rcases lt_or_eq_of_le hle with hlt | heq
        · have := (hc'_iff l u hu1).1.mpr hlt; rw [hfu] at this; linarith [hq3 l]
        · have := (hc'_iff l u hu1).2.mpr heq; rw [hfu] at this; linarith [hq3 l]
      · change S.baseMap (ψ.lift4DGlob (handleToEuc4 p')) = S.baseMap (handleToEuc4 q)
        rw [ψ.lift4DGlob_eq_on_disc (by simp [handleToEuc4, p']; linarith)]
        simp [handleToEuc4, p', hfu]
    · rcases mem_iUnion.mp hyT with ⟨l, hl⟩
      by_cases hlj : l = j
      · subst hlj; left; right; exact hl
      · exfalso; apply hy_notO; refine mem_iUnion₂.mpr ⟨l, hlj, ?_⟩
        rcases hl with ⟨z, ⟨⟨⟨θ, φ⟩, v⟩, ⟨h1, -⟩, rfl⟩, rfl⟩
        exact ⟨_, ⟨((θ, φ), v), ⟨torusPuncturedInt2D_subset h1, trivial⟩, rfl⟩, rfl⟩
    · rcases mem_iUnion.mp hyS with ⟨l, _, ⟨q, ⟨hq1, hq2⟩, rfl⟩, rfl⟩
      by_cases hlj : l = j
      · subst hlj; right
        have hq1_le : ‖(q.1 : Euc2)‖ ≤ 1 := mem_closedBall_zero_iff.mp q.1.2
        let u : Euc2 := ψ.invFun q.1.1
        have hu1 : ‖u‖ ≤ 1 := ψ.inv_norm_le_one q.1.1 hq1_le
        have hfu : ψ.toFun u = q.1.1 := ψ.right_inv q.1.1 (by linarith)
        let p' : StandardHandle := (⟨u, mem_closedBall_zero_iff.mpr hu1⟩, q.2)
        refine ⟨handleToEuc4 p', ⟨p', ⟨(hc'_iff l u hu1).2.mp (hfu.symm ▸ hq1), hq2⟩, rfl⟩, ?_⟩
        change S.baseMap (ψ.lift4DGlob (handleToEuc4 p')) = S.baseMap (handleToEuc4 q)
        rw [ψ.lift4DGlob_eq_on_disc (by simp [handleToEuc4, p']; linarith)]
        simp [handleToEuc4, p', hfu]
      · exfalso; apply hy_notO; refine mem_iUnion₂.mpr ⟨l, hlj, ?_⟩
        have hmem : S.baseMap (handleToEuc4 q) ∈ S.baseMap '' (handleToEuc4 '' punctureSeam g l) :=
          ⟨handleToEuc4 q, ⟨q, hq1, rfl⟩, rfl⟩
        rw [← S.base_inter_torus l] at hmem; exact hmem.2
  let res := SmoothModelSurfaceStage4D.ofMultiPuncturedBase hg c' r' hr'0 hc'_in hc'_disj
    F UF hUF_open hF_cd hF_bij hF_dom hF_inj hF_K hF_b
    S.torusMap S.torusOpenDom S.isOpen_torusOpenDom S.contMDiffOn_torusMap S.bij_fderiv_torusMap
    S.torus_subset_dom S.injOn_torus S.torus_pw_disjoint htor_K seamParam' hseam_glue hbase_inter_torus hseam_open
  exact ⟨res.1, by
    rcases res.2 with ⟨hG, hth, hbA, hbB⟩
    refine ⟨hG, ?_, fun j p => (hbA j p).trans (S.basisA_eq j p).symm,
      fun j p => (hbB j p).trans (S.basisB_eq j p).symm⟩
    rw [hth, hF_img_eq, ← S.thickening_eq]⟩

/-- Reparametrized height-`h` `SmoothModelGrope4D` under `ψ : DiscAuto2D`, preserving `bodyCarrier`,
`capsCarrier`, and `openCapsCarrier` identically! -/
def SmoothModelGrope4D.reparamDiscAuto
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} :
    ∀ {h : ℕ} {b : FramedDiskBoundary M K} (G : SmoothModelGrope4D b h) (ψ : DiscAuto2D),
      { G' : SmoothModelGrope4D (b.reparamDiscAuto ψ) h //
        SmoothModelGrope4D.bodyCarrier G' = SmoothModelGrope4D.bodyCarrier G ∧
        SmoothModelGrope4D.capsCarrier G' = SmoothModelGrope4D.capsCarrier G ∧
        SmoothModelGrope4D.openCapsCarrier G' = SmoothModelGrope4D.openCapsCarrier G } := by
  intro h
  cases h with
  | zero =>
    intro b C ψ
    exact ⟨SmoothCap4D.reparamDiscAuto C ψ, b.range_reparamDiscAuto ψ,
      by dsimp only [SmoothModelGrope4D.capsCarrier, smoothModelGropeLevel]; exact SmoothCap4D.reparamDiscAuto_range_eq C ψ,
      by dsimp only [SmoothModelGrope4D.openCapsCarrier, smoothModelGropeLevel]; exact SmoothCap4D.reparamDiscAuto_open_eq C ψ⟩
  | succ h =>
    intro b G ψ
    classical
    let G0 : SmoothModelGropeStep b (smoothModelGropeLevel K h).Grope (smoothModelGropeLevel K h).Grope
        (fun {b'} => (smoothModelGropeLevel K h).bodyCarrier)
        (fun {b'} => (smoothModelGropeLevel K h).openCapsCarrier)
        (fun {b'} => (smoothModelGropeLevel K h).bodyCarrier)
        (fun {b'} => (smoothModelGropeLevel K h).openCapsCarrier) := G
    let sr := G0.stage.reparamDiscAuto ψ
    let S' := sr.1
    have hG : S'.toThickened.genus = G0.stage.toThickened.genus := sr.2.choose
    have hS'_thick : S'.toThickened.thickening = G0.stage.toThickened.thickening := sr.2.choose_spec.1
    have hbA : ∀ (j : Fin G0.stage.toThickened.genus) (p : attachingRegion),
        (S'.toThickened.basisA (j.cast hG.symm)).map p = (G0.stage.toThickened.basisA j).map p :=
      sr.2.choose_spec.2.1
    have hbB : ∀ (j : Fin G0.stage.toThickened.genus) (p : attachingRegion),
        (S'.toThickened.basisB (j.cast hG.symm)).map p = (G0.stage.toThickened.basisB j).map p :=
      sr.2.choose_spec.2.2
    have hbA' : ∀ (j : Fin S'.toThickened.genus) (p : attachingRegion),
        (G0.stage.toThickened.basisA (j.cast hG)).map p = (S'.toThickened.basisA j).map p := fun j p => by
      have h := (hbA (j.cast hG) p).symm
      rwa [show (j.cast hG).cast hG.symm = j from Fin.ext rfl] at h
    have hbB' : ∀ (j : Fin S'.toThickened.genus) (p : attachingRegion),
        (G0.stage.toThickened.basisB (j.cast hG)).map p = (S'.toThickened.basisB j).map p := fun j p => by
      have h := (hbB (j.cast hG) p).symm
      rwa [show (j.cast hG).cast hG.symm = j from Fin.ext rfl] at h
    let cA : ∀ j : Fin S'.toThickened.genus, SmoothModelGrope4D (S'.toThickened.basisA j) h :=
      fun j => SmoothModelGrope4D.retagBoundary (hbA' j) (G0.childA (j.cast hG))
    let cB : ∀ j : Fin S'.toThickened.genus, SmoothModelGrope4D (S'.toThickened.basisB j) h :=
      fun j => SmoothModelGrope4D.retagBoundary (hbB' j) (G0.childB (j.cast hG))
    have hcA_body : ∀ j, (smoothModelGropeLevel K h).bodyCarrier (cA j) =
        (smoothModelGropeLevel K h).bodyCarrier (G0.childA (j.cast hG)) :=
      fun j => (SmoothModelGrope4D.retagBoundary_carriers (hbA' j) (G0.childA (j.cast hG))).1
    have hcB_body : ∀ j, (smoothModelGropeLevel K h).bodyCarrier (cB j) =
        (smoothModelGropeLevel K h).bodyCarrier (G0.childB (j.cast hG)) :=
      fun j => (SmoothModelGrope4D.retagBoundary_carriers (hbB' j) (G0.childB (j.cast hG))).1
    have hcA_caps : ∀ j, (smoothModelGropeLevel K h).capsCarrier (cA j) =
        (smoothModelGropeLevel K h).capsCarrier (G0.childA (j.cast hG)) :=
      fun j => (SmoothModelGrope4D.retagBoundary_carriers (hbA' j) (G0.childA (j.cast hG))).2.1
    have hcB_caps : ∀ j, (smoothModelGropeLevel K h).capsCarrier (cB j) =
        (smoothModelGropeLevel K h).capsCarrier (G0.childB (j.cast hG)) :=
      fun j => (SmoothModelGrope4D.retagBoundary_carriers (hbB' j) (G0.childB (j.cast hG))).2.1
    have hcA_open : ∀ j, (smoothModelGropeLevel K h).openCapsCarrier (cA j) =
        (smoothModelGropeLevel K h).openCapsCarrier (G0.childA (j.cast hG)) :=
      fun j => (SmoothModelGrope4D.retagBoundary_carriers (hbA' j) (G0.childA (j.cast hG))).2.2
    have hcB_open : ∀ j, (smoothModelGropeLevel K h).openCapsCarrier (cB j) =
        (smoothModelGropeLevel K h).openCapsCarrier (G0.childB (j.cast hG)) :=
      fun j => (SmoothModelGrope4D.retagBoundary_carriers (hbB' j) (G0.childB (j.cast hG))).2.2
    have hUnionA_body : (⋃ j : Fin S'.toThickened.genus, (smoothModelGropeLevel K h).bodyCarrier (cA j)) =
        ⋃ j : Fin G0.stage.toThickened.genus, (smoothModelGropeLevel K h).bodyCarrier (G0.childA j) := by
      ext y; simp only [mem_iUnion, hcA_body]
      exact ⟨fun ⟨j, hj⟩ => ⟨j.cast hG, hj⟩, fun ⟨j, hj⟩ => ⟨j.cast hG.symm, by simpa using hj⟩⟩
    have hUnionB_body : (⋃ j : Fin S'.toThickened.genus, (smoothModelGropeLevel K h).bodyCarrier (cB j)) =
        ⋃ j : Fin G0.stage.toThickened.genus, (smoothModelGropeLevel K h).bodyCarrier (G0.childB j) := by
      ext y; simp only [mem_iUnion, hcB_body]
      exact ⟨fun ⟨j, hj⟩ => ⟨j.cast hG, hj⟩, fun ⟨j, hj⟩ => ⟨j.cast hG.symm, by simpa using hj⟩⟩
    have hUnionA_caps : (⋃ j : Fin S'.toThickened.genus, (smoothModelGropeLevel K h).capsCarrier (cA j)) =
        ⋃ j : Fin G0.stage.toThickened.genus, (smoothModelGropeLevel K h).capsCarrier (G0.childA j) := by
      ext y; simp only [mem_iUnion, hcA_caps]
      exact ⟨fun ⟨j, hj⟩ => ⟨j.cast hG, hj⟩, fun ⟨j, hj⟩ => ⟨j.cast hG.symm, by simpa using hj⟩⟩
    have hUnionB_caps : (⋃ j : Fin S'.toThickened.genus, (smoothModelGropeLevel K h).capsCarrier (cB j)) =
        ⋃ j : Fin G0.stage.toThickened.genus, (smoothModelGropeLevel K h).capsCarrier (G0.childB j) := by
      ext y; simp only [mem_iUnion, hcB_caps]
      exact ⟨fun ⟨j, hj⟩ => ⟨j.cast hG, hj⟩, fun ⟨j, hj⟩ => ⟨j.cast hG.symm, by simpa using hj⟩⟩
    have hUnionA_open : (⋃ j : Fin S'.toThickened.genus, (smoothModelGropeLevel K h).openCapsCarrier (cA j)) =
        ⋃ j : Fin G0.stage.toThickened.genus, (smoothModelGropeLevel K h).openCapsCarrier (G0.childA j) := by
      ext y; simp only [mem_iUnion, hcA_open]
      exact ⟨fun ⟨j, hj⟩ => ⟨j.cast hG, hj⟩, fun ⟨j, hj⟩ => ⟨j.cast hG.symm, by simpa using hj⟩⟩
    have hUnionB_open : (⋃ j : Fin S'.toThickened.genus, (smoothModelGropeLevel K h).openCapsCarrier (cB j)) =
        ⋃ j : Fin G0.stage.toThickened.genus, (smoothModelGropeLevel K h).openCapsCarrier (G0.childB j) := by
      ext y; simp only [mem_iUnion, hcB_open]
      exact ⟨fun ⟨j, hj⟩ => ⟨j.cast hG, hj⟩, fun ⟨j, hj⟩ => ⟨j.cast hG.symm, by simpa using hj⟩⟩
    let G' : SmoothModelGrope4D (b.reparamDiscAuto ψ) (h + 1) :=
      { stage := S'
        childA := cA
        childB := cB
        childA_inter_stage := fun j => by
          rw [hcA_body j, hS'_thick, G0.childA_inter_stage (j.cast hG)]
          ext y; simp only [mem_range]; exact ⟨fun ⟨p, hp⟩ => ⟨p, (hbA' j p).symm.trans hp⟩,
            fun ⟨p, hp⟩ => ⟨p, (hbA' j p).trans hp⟩⟩
        childB_inter_stage := fun j => by
          rw [hcB_body j, hS'_thick, G0.childB_inter_stage (j.cast hG)]
          ext y; simp only [mem_range]; exact ⟨fun ⟨p, hp⟩ => ⟨p, (hbB' j p).symm.trans hp⟩,
            fun ⟨p, hp⟩ => ⟨p, (hbB' j p).trans hp⟩⟩
        child_body_pw := fun x y hxy => by
          rcases x with j₁ | j₁ <;> rcases y with j₂ | j₂ <;> simp only [Sum.elim_inl, Sum.elim_inr]
          · rw [hcA_body j₁, hcA_body j₂]
            exact G0.child_body_pw (show (Sum.inl (j₁.cast hG) : Fin _ ⊕ Fin _) ≠ Sum.inl (j₂.cast hG) by
              intro hEq; exact hxy (congrArg Sum.inl (Fin.ext (congrArg Fin.val (Sum.inl.inj hEq)))))
          · rw [hcA_body j₁, hcB_body j₂]
            exact G0.child_body_pw (show (Sum.inl (j₁.cast hG) : Fin _ ⊕ Fin _) ≠ Sum.inr (j₂.cast hG) by simp)
          · rw [hcB_body j₁, hcA_body j₂]
            exact G0.child_body_pw (show (Sum.inr (j₁.cast hG) : Fin _ ⊕ Fin _) ≠ Sum.inl (j₂.cast hG) by simp)
          · rw [hcB_body j₁, hcB_body j₂]
            exact G0.child_body_pw (show (Sum.inr (j₁.cast hG) : Fin _ ⊕ Fin _) ≠ Sum.inr (j₂.cast hG) by
              intro hEq; exact hxy (congrArg Sum.inr (Fin.ext (congrArg Fin.val (Sum.inr.inj hEq)))))
        child_openCaps_disj_body := fun x => by
          have hBodyEq : S'.toThickened.thickening ∪ (⋃ j, (smoothModelGropeLevel K h).bodyCarrier (cA j)) ∪
              (⋃ j, (smoothModelGropeLevel K h).bodyCarrier (cB j)) =
              G0.stage.toThickened.thickening ∪ (⋃ j, (smoothModelGropeLevel K h).bodyCarrier (G0.childA j)) ∪
              (⋃ j, (smoothModelGropeLevel K h).bodyCarrier (G0.childB j)) := by
            rw [hS'_thick, hUnionA_body, hUnionB_body]
          cases x with
          | inl j =>
            simp only [Sum.elim_inl]; rw [hcA_open j, hBodyEq]
            exact G0.child_openCaps_disj_body (Sum.inl (j.cast hG))
          | inr j =>
            simp only [Sum.elim_inr]; rw [hcB_open j, hBodyEq]
            exact G0.child_openCaps_disj_body (Sum.inr (j.cast hG)) }
    exact ⟨G',
      by change S'.toThickened.thickening ∪ (⋃ j, (smoothModelGropeLevel K h).bodyCarrier (cA j)) ∪
          (⋃ j, (smoothModelGropeLevel K h).bodyCarrier (cB j)) = _
         rw [hS'_thick, hUnionA_body, hUnionB_body]; rfl,
      by change (⋃ j, (smoothModelGropeLevel K h).capsCarrier (cA j)) ∪
          (⋃ j, (smoothModelGropeLevel K h).capsCarrier (cB j)) = _
         rw [hUnionA_caps, hUnionB_caps]; rfl,
      by change (⋃ j, (smoothModelGropeLevel K h).openCapsCarrier (cA j)) ∪
          (⋃ j, (smoothModelGropeLevel K h).openCapsCarrier (cB j)) = _
         rw [hUnionA_open, hUnionB_open]; rfl⟩

end MobiusDiscAutomorphisms

end Poincare4DModern.Core
