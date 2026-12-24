import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4Prop16_2Gropes4D
import Mathlib.Topology.Homotopy.Contractible
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Smooth realization lemmas for Proposition 16.2

The constructions use the full framed attaching regions. In particular, an open cap
means the image of the open core disc times the *closed* normal disc.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

section Attachments

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M]
  [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
variable {K : Set M} {b : FramedDiskBoundary M K}

private theorem heightOne_openCaps_subset_caps {N : Type} [MetricSpace N] [ChartedSpace Euc4 N]
    [IsManifold (𝓘(ℝ, Euc4)) ∞ N] {K : Set N} {b : FramedDiskBoundary N K}
    (G : SmoothModelGrope4D b 1) : G.openCapsCarrier ⊆ G.capsCarrier :=
  union_subset_union (iUnion_mono fun _ => image_subset_range _ _)
    (iUnion_mono fun _ => image_subset_range _ _)

private theorem heightOne_body_eq (G : SmoothModelGrope4D b 1) :
    G.bodyCarrier = G.stage.toThickened.thickening :=
  subset_antisymm
    (union_subset (union_subset Subset.rfl (iUnion_subset G.stage.toThickened.basisA_subset))
      (iUnion_subset G.stage.toThickened.basisB_subset))
    (subset_union_left.trans subset_union_left)

private abbrev openCap (C : SmoothCap4D b) : Set M :=
  C.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}

/-- Attach smooth framed caps to an embedded positive-genus stage. Cap-cap intersections
are allowed. Each open cap must avoid the entire stage thickening. -/
def smoothModelGropeOne_of_basis_caps (S : SmoothModelSurfaceStage4D b)
    (A : ∀ j, SmoothCap4D (S.toThickened.basisA j))
    (B : ∀ j, SmoothCap4D (S.toThickened.basisB j))
    (hA : ∀ j, Disjoint (openCap (A j)) S.toThickened.thickening)
    (hB : ∀ j, Disjoint (openCap (B j)) S.toThickened.thickening) :
    SmoothModelGrope4D b 1 where
  stage := S
  childA := A
  childB := B
  childA_inter_stage := fun j => inter_eq_left.mpr (S.toThickened.basisA_subset j)
  childB_inter_stage := fun j => inter_eq_left.mpr (S.toThickened.basisB_subset j)
  child_body_pw := S.toThickened.basis_pairwiseDisjoint
  child_openCaps_disj_body := by
    have hSub : S.toThickened.thickening ∪
        (⋃ j, Set.range (S.toThickened.basisA j).map) ∪
        (⋃ j, Set.range (S.toThickened.basisB j).map) ⊆ S.toThickened.thickening :=
      union_subset (union_subset Subset.rfl (iUnion_subset S.toThickened.basisA_subset))
        (iUnion_subset S.toThickened.basisB_subset)
    intro i
    cases i with
    | inl j => exact (hA j).mono_right hSub
    | inr j => exact (hB j).mono_right hSub

/-- The carrier of the capped stage is controlled by the stage and the full cap framings. -/
theorem smoothModelGropeOne_of_basis_caps_carrier (S : SmoothModelSurfaceStage4D b)
    (A : ∀ j, SmoothCap4D (S.toThickened.basisA j))
    (B : ∀ j, SmoothCap4D (S.toThickened.basisB j))
    (hA : ∀ j, Disjoint (openCap (A j)) S.toThickened.thickening)
    (hB : ∀ j, Disjoint (openCap (B j)) S.toThickened.thickening) :
    (smoothModelGropeOne_of_basis_caps S A B hA hB).carrier =
      S.toThickened.thickening ∪
        ((⋃ j, Set.range (A j).disc.framing) ∪ (⋃ j, Set.range (B j).disc.framing)) := by
  rw [SmoothModelGrope4D.carrier, heightOne_body_eq]
  rfl

/-- Assemble Stage 2 from embedded resolutions and smooth caps on their new basis.
The separation hypothesis is imposed on the open framed caps of the resolved stages. -/
theorem prop16_2_stage2_from_smooth_caps (S : SmoothModelSurfaceStage4D b)
    (R : ∀ i : Fin S.toThickened.genus ⊕ Fin S.toThickened.genus,
      SmoothModelSurfaceStage4D (Sum.elim S.toThickened.basisA S.toThickened.basisB i))
    (A : ∀ i j, SmoothCap4D ((R i).toThickened.basisA j))
    (B : ∀ i j, SmoothCap4D ((R i).toThickened.basisB j))
    (hSeam : ∀ i, (R i).toThickened.thickening ∩ S.toThickened.thickening =
      Set.range (Sum.elim S.toThickened.basisA S.toThickened.basisB i).map)
    (hBodies : Pairwise (Disjoint on fun i => (R i).toThickened.thickening))
    (hA : ∀ i j, Disjoint (openCap (A i j))
      (S.toThickened.thickening ∪ ⋃ l, (R l).toThickened.thickening))
    (hB : ∀ i j, Disjoint (openCap (B i j))
      (S.toThickened.thickening ∪ ⋃ l, (R l).toThickened.thickening))
    (hFinA : ∀ i j, (A i j).disc.doublePoints.Finite)
    (hFinB : ∀ i j, (B i j).disc.doublePoints.Finite) :
    Nonempty (Stage2BasisAttachments S) := by
  let H := S.toThickened.thickening ∪ ⋃ l, (R l).toThickened.thickening
  have hSub (i : Fin S.toThickened.genus ⊕ Fin S.toThickened.genus) :
      (R i).toThickened.thickening ⊆ H :=
    (subset_iUnion (fun l => (R l).toThickened.thickening) i).trans subset_union_right
  let G := fun i => smoothModelGropeOne_of_basis_caps (R i) (A i) (B i)
    (fun j => (hA i j).mono_right (hSub i)) (fun j => (hB i j).mono_right (hSub i))
  have hBody : ∀ i, (G i).bodyCarrier = (R i).toThickened.thickening :=
    fun i => heightOne_body_eq (G i)
  have hCaps : ∀ i, Disjoint (G i).openCapsCarrier H := by
    intro i
    exact ((disjoint_iUnion_left.mpr (hA i)).union_left (disjoint_iUnion_left.mpr (hB i)))
  have hSum : ∀ i, Sum.elim (fun j => (G (.inl j)).bodyCarrier)
      (fun j => (G (.inr j)).bodyCarrier) i = (R i).toThickened.thickening := by
    intro i
    cases i <;> apply hBody
  refine ⟨{
    A := fun j => G (.inl j)
    B := fun j => G (.inr j)
    seamA := fun j => (congrArg (· ∩ S.toThickened.thickening) (hBody (.inl j))).trans (hSeam (.inl j))
    seamB := fun j => (congrArg (· ∩ S.toThickened.thickening) (hBody (.inr j))).trans (hSeam (.inr j))
    branchBodiesDisjoint := fun i l hil => by
      change Disjoint (Sum.elim (fun j => (G (.inl j)).bodyCarrier)
        (fun j => (G (.inr j)).bodyCarrier) i)
        (Sum.elim (fun j => (G (.inl j)).bodyCarrier) (fun j => (G (.inr j)).bodyCarrier) l)
      rw [hSum i, hSum l]
      exact hBodies hil
    openCapsAvoidBody := ?_
    finiteAA := fun j l => hFinA (.inl j) l
    finiteAB := fun j l => hFinB (.inl j) l
    finiteBA := fun j l => hFinA (.inr j) l
    finiteBB := fun j l => hFinB (.inr j) l }⟩
  have hUnion :
      S.toThickened.thickening ∪ (⋃ j, (G (.inl j)).bodyCarrier) ∪
        (⋃ j, (G (.inr j)).bodyCarrier) ⊆ H :=
    union_subset (union_subset subset_union_left (iUnion_subset fun j => (hBody (.inl j)).symm ▸ hSub (.inl j)))
      (iUnion_subset fun j => (hBody (.inr j)).symm ▸ hSub (.inr j))
  intro i
  cases i with
  | inl j => exact (hCaps (.inl j)).mono_right hUnion
  | inr j => exact (hCaps (.inr j)).mono_right hUnion

end Attachments

section EuclideanBasisB

private theorem realization_fst_apply (x : Euc4) :
    euc4FstCLM x = (euc4ToEuc2Prod x).1 := rfl

private theorem realization_snd_apply (x : Euc4) :
    euc4SndCLM x = (euc4ToEuc2Prod x).2 := rfl

private def basisBBeta (t : ℝ) : ℝ := 1 - Real.sin t / 4

private def basisBOffset (t : ℝ) : ℝ :=
  1 - Real.cos t / 4 - basisBBeta t ^ 2 / 4

private def basisBFramedMap (z : Euc4) : Euc4 :=
  let a := euc4SndCLM z 0 / 8
  let t := euc4SndCLM z 1 / 8
  let y := basisBBeta t • euc4FstCLM z
  euc2ProdToEuc4 ((basisBOffset t + ‖y‖ ^ 2 / 4) • rotAngle2D a torusAntiE0, y)

private theorem basisB_angle_bounds {t : ℝ} (ht : |t| ≤ 1 / 4) :
    |Real.sin t| ≤ 1 / 4 ∧ 31 / 32 ≤ Real.cos t ∧
    15 / 16 ≤ basisBBeta t ∧ basisBBeta t ≤ 17 / 16 := by
  have hs := (Real.abs_sin_le_abs (x := t)).trans ht
  have ht2 : t ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg t) ht 2
  exact ⟨hs, by linarith [Real.one_sub_sq_div_two_le_cos (x := t)],
    by unfold basisBBeta; linarith [(abs_le.mp hs).2],
    by unfold basisBBeta; linarith [(abs_le.mp hs).1]⟩

private theorem basisBOffset_pos {t : ℝ} (ht : |t| ≤ 1 / 4) : 0 < basisBOffset t := by
  obtain ⟨_, _, hl, hu⟩ := basisB_angle_bounds ht
  have hsq := pow_le_pow_left₀ (show 0 ≤ basisBBeta t by linarith) hu 2
  unfold basisBOffset
  nlinarith only [Real.cos_le_one t, hsq]

private theorem basisBOffset_smooth : ContDiff ℝ ∞ basisBOffset := by
  unfold basisBOffset basisBBeta
  fun_prop

private theorem basisBOffset_deriv (t : ℝ) :
    HasDerivAt basisBOffset (Real.sin t / 4 + basisBBeta t * Real.cos t / 8) t := by
  have hβ : HasDerivAt basisBBeta (-Real.cos t / 4) t := by
    change HasDerivAt (fun x => 1 - Real.sin x / 4) (-Real.cos t / 4) t
    convert ((Real.hasDerivAt_sin t).div_const 4).const_sub 1 using 1
    ring
  have ht := (((Real.hasDerivAt_cos t).div_const 4).const_sub 1).sub ((hβ.pow 2).div_const 4)
  convert ht using 1
  · funext x
    simp [basisBOffset, Pi.pow_apply]
  · ring

private theorem basisBOffset_deriv_pos {t : ℝ} (ht : |t| ≤ 1 / 4) :
    0 < Real.sin t / 4 + basisBBeta t * Real.cos t / 8 := by
  obtain ⟨hs, hc, hb, _⟩ := basisB_angle_bounds ht
  have hm := mul_le_mul hb hc (by norm_num : (0 : ℝ) ≤ 31 / 32)
    (show 0 ≤ basisBBeta t by linarith)
  linarith only [hm, (abs_le.mp hs).1]

private theorem basisBOffset_strictMono : StrictMonoOn basisBOffset (Icc (-(1 / 4)) (1 / 4)) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _) basisBOffset_smooth.continuous.continuousOn
  intro t ht
  rw [(basisBOffset_deriv t).deriv]
  have hh : t ∈ Icc (-(1 / 4 : ℝ)) (1 / 4) := interior_subset ht
  exact basisBOffset_deriv_pos (abs_le.mpr hh)

private theorem basisBFramedMap_smooth : ContDiff ℝ ∞ basisBFramedMap := by
  let a : Euc4 → ℝ := fun z => euc4SndCLM z 0 / 8
  let t : Euc4 → ℝ := fun z => euc4SndCLM z 1 / 8
  have ha : ContDiff ℝ ∞ a :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp euc4SndCLM.contDiff).div_const _
  have ht : ContDiff ℝ ∞ t :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp euc4SndCLM.contDiff).div_const _
  let Y := fun z => basisBBeta (t z) • euc4FstCLM z
  have hY : ContDiff ℝ ∞ Y :=
    (contDiff_const.sub ((Real.contDiff_sin.comp ht).div_const _)).smul euc4FstCLM.contDiff
  have hN : ContDiff ℝ ∞ fun z => rotAngle2D (a z) torusAntiE0 := by
    simp only [rotAngle2D_torusAntiE0]
    apply (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp
    apply contDiff_pi.mpr
    intro i
    fin_cases i
    · exact (Real.contDiff_cos.comp ha).neg
    · exact (Real.contDiff_sin.comp ha).neg
  exact euc2ProdToEuc4CLM.contDiff.comp
    ((((basisBOffset_smooth.comp ht).add (((contDiff_norm_sq ℝ).comp hY).div_const _)).smul hN).prodMk hY)

private def basisBReadOffset (z : Euc4) : ℝ :=
  ‖euc4FstCLM z‖ - ‖euc4SndCLM z‖ ^ 2 / 4

private def basisBReadAngle (z : Euc4) : ℝ :=
  Real.arcsin (-(euc4FstCLM z 1) / ‖euc4FstCLM z‖)

private theorem basisB_readOffset (z : Euc4) (ht : |euc4SndCLM z 1 / 8| ≤ 1 / 4) :
    basisBReadOffset (basisBFramedMap z) = basisBOffset (euc4SndCLM z 1 / 8) := by
  have hp : 0 < basisBOffset ((euc4ToEuc2Prod z).2 1 / 8) := basisBOffset_pos ht
  unfold basisBReadOffset basisBFramedMap
  simp only [realization_fst_apply, realization_snd_apply, euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul,
    norm_rotAngle2D, norm_torusAntiE0, Real.norm_eq_abs, mul_one]
  rw [abs_of_pos (by positivity : 0 < basisBOffset ((euc4ToEuc2Prod z).2 1 / 8) +
    (|basisBBeta ((euc4ToEuc2Prod z).2 1 / 8)| * ‖(euc4ToEuc2Prod z).1‖) ^ 2 / 4)]
  ring

private theorem basisB_readAngle_arg (z : Euc4) (ht : |euc4SndCLM z 1 / 8| ≤ 1 / 4) :
    -(euc4FstCLM (basisBFramedMap z) 1) / ‖euc4FstCLM (basisBFramedMap z)‖ =
      Real.sin (euc4SndCLM z 0 / 8) := by
  have hp : 0 < basisBOffset ((euc4ToEuc2Prod z).2 1 / 8) := basisBOffset_pos ht
  unfold basisBFramedMap
  simp only [realization_fst_apply, realization_snd_apply, euc4ToEuc2Prod_euc2ProdToEuc4, PiLp.smul_apply,
    smul_eq_mul, rotAngle2D_torusAntiE0, Matrix.cons_val_one, Matrix.cons_val_zero,
    norm_smul, Real.norm_eq_abs]
  have hnorm : ‖(WithLp.toLp 2 ![-Real.cos ((euc4ToEuc2Prod z).2 0 / 8),
      -Real.sin ((euc4ToEuc2Prod z).2 0 / 8)] : Euc2)‖ = 1 := by
    rw [← rotAngle2D_torusAntiE0, norm_rotAngle2D, norm_torusAntiE0]
  have hPos : 0 < basisBOffset ((euc4ToEuc2Prod z).2 1 / 8) +
      (|basisBBeta ((euc4ToEuc2Prod z).2 1 / 8)| * ‖(euc4ToEuc2Prod z).1‖) ^ 2 / 4 := by positivity
  rw [hnorm, mul_one, abs_of_pos hPos]
  field_simp

private theorem basisB_readAngle (z : Euc4)
    (ha : |euc4SndCLM z 0 / 8| ≤ 1 / 4) (ht : |euc4SndCLM z 1 / 8| ≤ 1 / 4) :
    basisBReadAngle (basisBFramedMap z) = euc4SndCLM z 0 / 8 := by
  rw [basisBReadAngle, basisB_readAngle_arg z ht]
  exact Real.arcsin_sin (by linarith [Real.two_le_pi, (abs_le.mp ha).1])
    (by linarith [Real.two_le_pi, (abs_le.mp ha).2])

private def basisBInverse (g : ℝ → ℝ) (z : Euc4) : Euc4 :=
  let t := g (basisBReadOffset z)
  euc2ProdToEuc4 ((basisBBeta t)⁻¹ • euc4SndCLM z,
    WithLp.toLp 2 ![8 * basisBReadAngle z, 8 * t])

private theorem basisB_leftInv_at (g : ℝ → ℝ) (z : Euc4)
    (ha : |euc4SndCLM z 0 / 8| ≤ 1 / 4) (ht : |euc4SndCLM z 1 / 8| ≤ 1 / 4)
    (hg : g (basisBOffset (euc4SndCLM z 1 / 8)) = euc4SndCLM z 1 / 8) :
    basisBInverse g (basisBFramedMap z) = z := by
  have hβ : basisBBeta (euc4SndCLM z 1 / 8) ≠ 0 := by
    linarith [(basisB_angle_bounds ht).2.2.1]
  unfold basisBInverse
  simp only [basisB_readOffset z ht, basisB_readAngle z ha ht, hg]
  have hY : euc4SndCLM (basisBFramedMap z) =
      basisBBeta (euc4SndCLM z 1 / 8) • euc4FstCLM z := by
    simp [basisBFramedMap, realization_snd_apply, euc4ToEuc2Prod_euc2ProdToEuc4]
  rw [hY, smul_smul, inv_mul_cancel₀ hβ, one_smul]
  have he : (WithLp.toLp 2 ![8 * (euc4SndCLM z 0 / 8), 8 * (euc4SndCLM z 1 / 8)] : Euc2) =
      euc4SndCLM z := by
    ext i
    fin_cases i <;> simp <;> ring
  rw [he]
  exact euc2ProdToEuc4_euc4ToEuc2Prod z

private theorem basisB_regular (z : Euc4) (ha : |euc4SndCLM z 0 / 8| < 1 / 4)
    (ht : |euc4SndCLM z 1 / 8| < 1 / 4) : Bijective (fderiv ℝ basisBFramedMap z) := by
  let t := euc4SndCLM z 1 / 8
  have ht0 := (basisBOffset_deriv_pos ht.le).ne'
  have hd := basisBOffset_smooth.contDiffAt.hasStrictDerivAt' (basisBOffset_deriv t) (by simp)
  let g := hd.localInverse _ _ _ ht0
  have hg : ∀ᶠ q in 𝓝 t, g (basisBOffset q) = q := hd.eventually_left_inverse ht0
  have hcont (i : Fin 2) : Continuous fun q : Euc4 => euc4SndCLM q i / 8 :=
    ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp euc4SndCLM.continuous).div_const _
  have hEv : basisBInverse g ∘ basisBFramedMap =ᶠ[𝓝 z] id := by
    have hNear : ∀ᶠ q in 𝓝 z, g (basisBOffset (euc4SndCLM q 1 / 8)) = euc4SndCLM q 1 / 8 :=
      (hcont 1).continuousAt (show {v | g (basisBOffset v) = v} ∈ 𝓝 t from hg)
    filter_upwards [hNear,
      (isOpen_lt (hcont 0).abs continuous_const).mem_nhds ha,
      (isOpen_lt (hcont 1).abs continuous_const).mem_nhds ht] with q hq hqa hqt
    exact basisB_leftInv_at g q hqa.le hqt.le hq
  have hX : euc4FstCLM (basisBFramedMap z) ≠ 0 := by
    have hp : 0 < basisBOffset ((euc4ToEuc2Prod z).2 1 / 8) := basisBOffset_pos ht.le
    have hNorm : 0 < ‖euc4FstCLM (basisBFramedMap z)‖ := by
      simp only [basisBFramedMap, realization_fst_apply, realization_snd_apply, euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul,
        norm_rotAngle2D, norm_torusAntiE0, mul_one, Real.norm_eq_abs]
      apply abs_pos.mpr
      exact (show 0 < basisBOffset ((euc4ToEuc2Prod z).2 1 / 8) +
        (|basisBBeta ((euc4ToEuc2Prod z).2 1 / 8)| * ‖(euc4ToEuc2Prod z).1‖) ^ 2 / 4 by positivity).ne'
    exact norm_pos_iff.mp hNorm
  let y := basisBFramedMap z
  have hNorm : DifferentiableAt ℝ norm (euc4FstCLM y) :=
    (contDiffAt_norm ℝ hX).differentiableAt (by norm_num : (∞ : ℕ∞ω) ≠ 0)
  have hN := hNorm.comp y euc4FstCLM.differentiableAt
  have hSq : ContDiff ℝ ∞ (fun x : Euc2 => ‖x‖ ^ 2) := contDiff_norm_sq ℝ
  have hSqAt : DifferentiableAt ℝ (fun x : Euc2 => ‖x‖ ^ 2) (euc4SndCLM y) :=
    hSq.contDiffAt.differentiableAt (by simp)
  have hSqComp : DifferentiableAt ℝ (fun q : Euc4 => ‖euc4SndCLM q‖ ^ 2) y :=
    hSqAt.comp y euc4SndCLM.differentiableAt
  have hQuarter : DifferentiableAt ℝ (fun q : Euc4 => ‖euc4SndCLM q‖ ^ 2 / 4) y := by
    simpa only [div_eq_mul_inv] using hSqComp.mul_const ((4 : ℝ)⁻¹)
  have hOff : DifferentiableAt ℝ basisBReadOffset y := hN.sub hQuarter
  have hAng : DifferentiableAt ℝ basisBReadAngle y := by
    have hProj : ContDiff ℝ ∞ (fun q : Euc4 => euc4FstCLM q 1) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp euc4FstCLM.contDiff
    have hDen : ContDiffAt ℝ ∞ (fun q : Euc4 => ‖euc4FstCLM q‖) y :=
      (contDiffAt_norm ℝ hX).comp y euc4FstCLM.contDiff.contDiffAt
    have hArgSm : ContDiffAt ℝ ∞ (fun q : Euc4 => -(euc4FstCLM q 1) / ‖euc4FstCLM q‖) y :=
      hProj.contDiffAt.neg.div hDen (norm_ne_zero_iff.mpr hX)
    have hArg := hArgSm.differentiableAt (by simp)
    have hArgVal : -(euc4FstCLM y 1) / ‖euc4FstCLM y‖ ∈ Ioo (-1 : ℝ) 1 := by
      rw [show -(euc4FstCLM y 1) / ‖euc4FstCLM y‖ = Real.sin (euc4SndCLM z 0 / 8) from
        basisB_readAngle_arg z ht.le]
      have hs := (basisB_angle_bounds ha.le).1
      have hb := abs_le.mp hs
      exact ⟨by linarith [hb.1], by linarith [hb.2]⟩
    exact ((Real.contDiffAt_arcsin (n := ∞) (ne_of_gt hArgVal.1) (ne_of_lt hArgVal.2)).differentiableAt
      (by simp)).comp y hArg
  have hgAt : DifferentiableAt ℝ g (basisBReadOffset y) := by
    rw [show basisBReadOffset y = basisBOffset t from basisB_readOffset z ht.le]
    exact (hd.to_localInverse ht0).hasDerivAt.differentiableAt
  have hgVal : g (basisBReadOffset y) = t := by
    rw [show basisBReadOffset y = basisBOffset t from basisB_readOffset z ht.le]
    exact Filter.EventuallyEq.eq_of_nhds (show (g ∘ basisBOffset) =ᶠ[𝓝 t] id from hg)
  have hT := hgAt.comp y hOff
  have hBeta : Differentiable ℝ basisBBeta := by unfold basisBBeta; fun_prop
  have hB := hBeta.differentiableAt.comp y hT
  have hB' : basisBBeta (g (basisBReadOffset y)) ≠ 0 := by
    rw [hgVal]
    linarith [(basisB_angle_bounds ht.le).2.2.1]
  have hInv : DifferentiableAt ℝ (basisBInverse g) y := by
    apply euc2ProdToEuc4CLM.differentiableAt.comp
    refine ((hB.inv hB').smul euc4SndCLM.differentiableAt).prodMk ?_
    apply (EuclideanSpace.equiv (Fin 2) ℝ).symm.differentiableAt.comp
    apply differentiableAt_pi.mpr
    intro i
    fin_cases i
    · exact hAng.const_mul 8
    · exact hT.const_mul 8
  have hFD : DifferentiableAt ℝ basisBFramedMap z :=
    basisBFramedMap_smooth.contDiffAt.differentiableAt (by simp)
  have hComp : (fderiv ℝ (basisBInverse g) y).comp (fderiv ℝ basisBFramedMap z) =
      ContinuousLinearMap.id ℝ Euc4 := by
    change (fderiv ℝ (basisBInverse g) (basisBFramedMap z)).comp (fderiv ℝ basisBFramedMap z) = _
    rw [← fderiv_comp z hInv hFD, hEv.fderiv_eq, fderiv_id]
  have hi : Injective (fderiv ℝ basisBFramedMap z) := by
    intro a b hab
    have ha := DFunLike.congr_fun hComp a
    have hb := DFunLike.congr_fun hComp b
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at ha hb
    rw [hab] at ha
    exact ha.symm.trans hb
  exact ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hi⟩

private theorem basisB_handle_angle (p : StandardHandle) (i : Fin 2) :
    |(p.2 : Euc2) i / 8| ≤ 1 / 8 := by
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 8)]
  exact div_le_div_of_nonneg_right
    ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (p.2 : Euc2) i).trans
      (mem_closedBall_zero_iff.mp p.2.2)) (by norm_num)

private theorem basisB_angle_at_handle (p : StandardHandle) (i : Fin 2) :
    |euc4SndCLM (handleToEuc4 p) i / 8| ≤ 1 / 8 := by
  simpa only [realization_snd_apply, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using basisB_handle_angle p i

private theorem basisB_handle_formula (p : StandardHandle) :
    basisBFramedMap (handleToEuc4 p) =
      let t := (p.2 : Euc2) 1 / 8
      let y := basisBBeta t • (p.1 : Euc2)
      euc2ProdToEuc4 ((basisBOffset t + ‖y‖ ^ 2 / 4) •
        rotAngle2D ((p.2 : Euc2) 0 / 8) torusAntiE0, y) := by
  simp only [basisBFramedMap, handleToEuc4, realization_fst_apply, realization_snd_apply,
    euc4ToEuc2Prod_euc2ProdToEuc4]

private theorem basisB_handle_injective : Injective (basisBFramedMap ∘ handleToEuc4) := by
  intro p q h
  have ht (x : StandardHandle) (i : Fin 2) : |euc4SndCLM (handleToEuc4 x) i / 8| ≤ 1 / 4 :=
    (basisB_angle_at_handle x i).trans (by norm_num)
  have hOffset := congrArg basisBReadOffset h
  change basisBReadOffset (basisBFramedMap (handleToEuc4 p)) =
    basisBReadOffset (basisBFramedMap (handleToEuc4 q)) at hOffset
  rw [basisB_readOffset _ (ht p 1), basisB_readOffset _ (ht q 1)] at hOffset
  have hT := basisBOffset_strictMono.injOn (abs_le.mp (ht p 1)) (abs_le.mp (ht q 1)) hOffset
  have hAngle := congrArg basisBReadAngle h
  change basisBReadAngle (basisBFramedMap (handleToEuc4 p)) =
    basisBReadAngle (basisBFramedMap (handleToEuc4 q)) at hAngle
  rw [basisB_readAngle _ (ht p 0) (ht p 1), basisB_readAngle _ (ht q 0) (ht q 1)] at hAngle
  simp only [realization_snd_apply, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] at hT hAngle
  have hY := congrArg (fun z => (euc4ToEuc2Prod z).2) h
  change (euc4ToEuc2Prod (basisBFramedMap (handleToEuc4 p))).2 =
    (euc4ToEuc2Prod (basisBFramedMap (handleToEuc4 q))).2 at hY
  rw [basisB_handle_formula, basisB_handle_formula] at hY
  simp only [euc4ToEuc2Prod_euc2ProdToEuc4, ← hT] at hY
  have hβ : basisBBeta ((p.2 : Euc2) 1 / 8) ≠ 0 := by
    linarith [(basisB_angle_bounds ((basisB_handle_angle p 1).trans (by norm_num))).2.2.1]
  refine Prod.ext (Subtype.ext (smul_right_injective Euc2 hβ hY)) (Subtype.ext ?_)
  ext i
  fin_cases i
  · change (p.2 : Euc2) 0 = (q.2 : Euc2) 0
    linarith
  · change (p.2 : Euc2) 1 = (q.2 : Euc2) 1
    linarith

private theorem basisB_handle_agrees (p : attachingRegion) :
    basisBFramedMap (handleToEuc4 p.1) = torusBasisBMap p := by
  have hu := mem_sphere_zero_iff_norm.mp p.2
  have hb : 0 < basisBBeta ((p.1.2 : Euc2) 1 / 8) := by
    linarith [(basisB_angle_bounds ((basisB_handle_angle p.1 1).trans (by norm_num))).2.2.1]
  rw [basisB_handle_formula]
  unfold torusBasisBMap torusThickMap
  simp only [norm_smul, Real.norm_eq_abs, abs_of_pos hb, hu, mul_one, basisBOffset,
    sub_add_cancel, rotAngle2D_torusAntiE0, Matrix.cons_val_zero, Matrix.cons_val_one]
  congr 2 <;> simp [basisBBeta, div_eq_mul_inv] <;> ring_nf

private theorem basisB_factor_norms (p : StandardHandle) :
    let t := (p.2 : Euc2) 1 / 8
    let s := ‖(p.1 : Euc2)‖
    let z := basisBFramedMap (handleToEuc4 p)
    ‖(euc4ToEuc2Prod z).1‖ =
      1 - Real.cos t / 4 - (basisBBeta t) ^ 2 * (1 - s ^ 2) / 4 ∧
    ‖(euc4ToEuc2Prod z).2‖ = basisBBeta t * s := by
  let t := (p.2 : Euc2) 1 / 8
  have ht : |t| ≤ 1 / 4 := (basisB_handle_angle p 1).trans (by norm_num)
  have hB : 0 < basisBBeta t := by linarith [(basisB_angle_bounds ht).2.2.1]
  have hOff := basisBOffset_pos ht
  rw [basisB_handle_formula]
  simp only [euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_eq_abs,
    norm_rotAngle2D, norm_torusAntiE0, mul_one]
  rw [show |basisBBeta ((p.2 : Euc2) 1 / 8)| = basisBBeta t from abs_of_pos hB, abs_of_pos (by positivity : 0 < basisBOffset t + (basisBBeta t * ‖(p.1 : Euc2)‖) ^ 2 / 4)]
  constructor
  · unfold basisBOffset
    ring
  · rfl

private theorem torus_radial_sq_bound {z : Euc4} (hz : z ∈ modelPuncturedTorus4D) :
    (‖(euc4ToEuc2Prod z).1‖ - 1) ^ 2 + (‖(euc4ToEuc2Prod z).2‖ - 1) ^ 2 ≤ 1 / 16 := by
  rcases hz with ⟨⟨⟨θ, φ⟩, v⟩, -, rfl⟩
  have hv := mem_closedBall_zero_iff.mp v.2
  have hp (i : Fin 2) : 0 < 1 + (1 / 4 : ℝ) * v.1 i := by
    have h := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v.1 i).trans hv
    linarith [(abs_le.mp h).1]
  have hSq := pow_le_pow_left₀ (norm_nonneg (v : Euc2)) hv 2
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at hSq
  simp only [Real.norm_eq_abs, sq_abs] at hSq
  simp only [torusThickMap, euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_eq_abs,
    abs_of_pos (hp 0), abs_of_pos (hp 1), mem_sphere_zero_iff_norm.mp θ.2,
    mem_sphere_zero_iff_norm.mp φ.2, mul_one]
  nlinarith only [hSq]

private theorem basisB_open_avoids_torus (p : StandardHandle) (hp : (p.1 : Euc2) ∈ OpenD2) :
    basisBFramedMap (handleToEuc4 p) ∉ modelPuncturedTorus4D := by
  let t := (p.2 : Euc2) 1 / 8
  let s := ‖(p.1 : Euc2)‖
  let β := basisBBeta t
  have hs : s < 1 := mem_ball_zero_iff.mp hp
  have hs0 : 0 ≤ s := norm_nonneg _
  have ht := basisB_handle_angle p 1
  obtain ⟨_, hc, hb, _⟩ := basisB_angle_bounds (ht.trans (by norm_num))
  have hb0 : 0 < β := by change 0 < basisBBeta t; linarith
  have hSin : -(1 / 8 : ℝ) ≤ Real.sin t := (abs_le.mp ((Real.abs_sin_le_abs (x := t)).trans ht)).1
  let l := β * (1 - s)
  let d := β * (1 + s) / 4
  have hl : 0 < l := mul_pos hb0 (by linarith)
  have hd : 15 / 64 ≤ d := by
    have hh : β ≤ β * (1 + s) := by nlinarith [mul_nonneg hb0.le hs0]
    dsimp only [d]
    linarith
  have hDot : 0 < Real.cos t * d + Real.sin t := by
    have hm := mul_le_mul hc hd (by norm_num : (0 : ℝ) ≤ 15 / 64)
      (show 0 ≤ Real.cos t by linarith)
    linarith
  intro hT
  have hNorm := torus_radial_sq_bound hT
  have ⟨hX, hY⟩ := basisB_factor_norms p
  rw [hX, hY] at hNorm
  have hX' : 1 - Real.cos t / 4 - β ^ 2 * (1 - s ^ 2) / 4 - 1 = -Real.cos t / 4 - l * d := by
    dsimp [l, d]
    ring
  have hY' : β * s - 1 = -Real.sin t / 4 - l := by
    dsimp [β, basisBBeta, l]
    ring
  change (1 - Real.cos t / 4 - β ^ 2 * (1 - s ^ 2) / 4 - 1) ^ 2 +
    (β * s - 1) ^ 2 ≤ 1 / 16 at hNorm
  rw [hX', hY'] at hNorm
  have hEq : (-Real.cos t / 4 - l * d) ^ 2 + (-Real.sin t / 4 - l) ^ 2 =
      (Real.cos t ^ 2 + Real.sin t ^ 2) / 16 +
        l * (Real.cos t * d + Real.sin t) / 2 + (l * d) ^ 2 + l ^ 2 := by ring
  rw [hEq, Real.cos_sq_add_sin_sq] at hNorm
  linarith only [hNorm, mul_pos hl hDot, sq_nonneg (l * d), sq_nonneg l]

private theorem basisB_handle_mem_ball (p : StandardHandle) :
    basisBFramedMap (handleToEuc4 p) ∈ Metric.ball (0 : Euc4) 2 := by
  let z := basisBFramedMap (handleToEuc4 p)
  let t := (p.2 : Euc2) 1 / 8
  let s := ‖(p.1 : Euc2)‖
  have hS : s ≤ 1 := mem_closedBall_zero_iff.mp p.1.2
  obtain ⟨_, hc, hb, hb'⟩ := basisB_angle_bounds ((basisB_handle_angle p 1).trans (by norm_num))
  have hsq := pow_le_pow_left₀ (norm_nonneg (p.1 : Euc2)) hS 2
  obtain ⟨hX, hY⟩ := basisB_factor_norms p
  have hx : ‖(euc4ToEuc2Prod z).1‖ ≤ 1 := by
    change ‖(euc4ToEuc2Prod (basisBFramedMap (handleToEuc4 p))).1‖ ≤ 1
    rw [hX]
    have hprod := mul_nonneg (sq_nonneg (basisBBeta t)) (show 0 ≤ 1 - s ^ 2 by linarith)
    linarith
  have hy : ‖(euc4ToEuc2Prod z).2‖ ≤ 17 / 16 := by
    change ‖(euc4ToEuc2Prod (basisBFramedMap (handleToEuc4 p))).2‖ ≤ 17 / 16
    rw [hY]
    exact (mul_le_of_le_one_right (show 0 ≤ basisBBeta t by linarith) hS).trans hb'
  have hnorm : ‖z‖ ^ 2 = ‖(euc4ToEuc2Prod z).1‖ ^ 2 + ‖(euc4ToEuc2Prod z).2‖ ^ 2 := by
    conv_lhs => rw [← euc2ProdToEuc4_euc4ToEuc2Prod z]
    simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_two, euc2ProdToEuc4, mkEuc4,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Real.norm_eq_abs, sq_abs]
    ring
  apply mem_ball_zero_iff.mpr
  nlinarith only [hnorm, norm_nonneg z, pow_le_pow_left₀ (norm_nonneg _) hx 2,
    pow_le_pow_left₀ (norm_nonneg _) hy 2]

/-- An explicit embedded framed B cap for the Euclidean punctured torus. Its full
attaching region is exactly the canonical product framing, and its open framing
misses the torus thickening. -/
theorem exists_euclidean_framed_basisB_cap_ball_two :
    ∃ (b : FramedDiskBoundary Euc4 ∅) (C : SmoothCap4D b),
      b.map = torusBasisBMap ∧ Injective C.disc.framing ∧ C.disc.doublePoints = ∅ ∧
      Disjoint (openCap C) modelPuncturedTorus4D ∧
      Set.range C.disc.framing ⊆ Metric.ball (0 : Euc4) 2 := by
  let H : C(StandardHandle, Euc4) := ⟨basisBFramedMap ∘ handleToEuc4,
    basisBFramedMap_smooth.continuous.comp isEmbedding_handleToEuc4.continuous⟩
  have hInj : Injective H := basisB_handle_injective
  let b : FramedDiskBoundary Euc4 ∅ :=
    ⟨H ∘ Subtype.val, (H.continuous.isClosedEmbedding hInj).isEmbedding.comp IsEmbedding.subtypeVal,
      disjoint_empty _⟩
  let D : CInfFramedDisc b := {
    framing := H
    agrees_boundary := fun _ => rfl
    disjoint_K := disjoint_empty _
    locally_injective := fun _ => ⟨univ, univ_mem, hInj.injOn⟩
    extMap := basisBFramedMap
    contMDiff_extMap := basisBFramedMap_smooth.contMDiff
    extMap_eq := fun _ => rfl }
  let C : SmoothCap4D b := {
    disc := D
    bij_fderiv := fun p => by
      simp only [D, chartAt_self_eq, OpenPartialHomeomorph.refl_apply, id_comp]
      exact basisB_regular _ ((basisB_angle_at_handle p 0).trans_lt (by norm_num))
        ((basisB_angle_at_handle p 1).trans_lt (by norm_num))
    open_disj_bdy := by
      apply Set.disjoint_left.mpr
      rintro _ ⟨p, hp, rfl⟩ ⟨q, hq⟩
      have hpq : q.1 = p := hInj hq
      exact (ne_of_lt (mem_ball_zero_iff.mp hp))
        (hpq ▸ mem_sphere_zero_iff_norm.mp q.2) }
  refine ⟨b, C, funext basisB_handle_agrees, hInj, ?_, ?_, ?_⟩
  · apply eq_empty_iff_forall_notMem.mpr
    rintro ⟨p, q⟩ hpq
    exact hpq.1 (congrArg Prod.fst (hInj hpq.2))
  · exact Set.disjoint_left.mpr (by
      rintro _ ⟨p, hp, rfl⟩
      exact basisB_open_avoids_torus p hp)
  · rintro _ ⟨p, rfl⟩
    exact basisB_handle_mem_ball p

/-- The explicit B cap has the literal boundary of the B attachment of the genus-one
model stage. Its open framing avoids that stage's punctured-torus piece. -/
theorem exists_genusOne_modelStage_with_framed_basisB_cap_ball_two :
    ∃ (b : FramedDiskBoundary Euc4 ∅) (S : SmoothModelSurfaceStage4D b)
      (j : Fin S.toThickened.genus) (C : SmoothCap4D (S.toThickened.basisB j)),
      S.toThickened.genus = 1 ∧ Injective C.disc.framing ∧ C.disc.doublePoints = ∅ ∧
      Disjoint (openCap C) (S.torusMap j '' modelPuncturedTorus4D) ∧
      S.toThickened.thickening ∪ Set.range C.disc.framing ⊆ Metric.ball (0 : Euc4) 2 := by
  obtain ⟨b, S, hg, hTorus, hS⟩ := exists_genusOne_modelStage_ball_two
  let j := (0 : Fin 1).cast hg.symm
  obtain ⟨bB, C, hMap, hInj, hDP, hAvoid, hBall⟩ := exists_euclidean_framed_basisB_cap_ball_two
  have hEqMap : bB.map = (S.toThickened.basisB j).map := by
    funext p
    simp only [hMap, S.basisB_eq j, show S.torusMap j = id from hTorus, id_eq]
  have hEq : bB = S.toThickened.basisB j := by
    generalize h : S.toThickened.basisB j = b'
    rw [h] at hEqMap
    cases bB
    cases b'
    cases hEqMap
    rfl
  have hClear : Disjoint (openCap C) (S.torusMap j '' modelPuncturedTorus4D) := by
    rw [show S.torusMap j = id from hTorus, image_id]
    exact hAvoid
  have hResult (b' : FramedDiskBoundary Euc4 ∅) (he : bB = b') :
      ∃ C' : SmoothCap4D b', Injective C'.disc.framing ∧ C'.disc.doublePoints = ∅ ∧
        Disjoint (openCap C') (S.torusMap j '' modelPuncturedTorus4D) ∧
        S.toThickened.thickening ∪ Set.range C'.disc.framing ⊆ Metric.ball (0 : Euc4) 2 := by
    subst b'
    exact ⟨C, hInj, hDP, hClear, union_subset hS hBall⟩
  obtain ⟨C', hC'⟩ := hResult _ hEq
  exact ⟨b, S, j, C', hg, hC'⟩

end EuclideanBasisB

section Chart

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M]
  [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

private abbrev modelBall : Set Euc4 := Metric.ball 0 2

private structure ModelBallChart (M : Type) [MetricSpace M] [ChartedSpace Euc4 M]
    [IsManifold (𝓘(ℝ, Euc4)) ∞ M] where
  map : Euc4 → M
  smooth : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ map modelBall
  regular : ∀ z ∈ modelBall, Bijective (fderiv ℝ (chartAt Euc4 (map z) ∘ map) z)
  injective : InjOn map modelBall

private theorem ModelBallChart.comp_regular (φ : ModelBallChart M) {f : Euc4 → Euc4}
    {z : Euc4} (hf : ContDiffAt ℝ ∞ f z) (hz : f z ∈ modelBall)
    (hBij : Bijective (fderiv ℝ f z)) :
    Bijective (fderiv ℝ (chartAt Euc4 (φ.map (f z)) ∘ φ.map ∘ f) z) := by
  let e := chartAt Euc4 (φ.map (f z))
  have he := contMDiffAt_of_mem_maximalAtlas
    (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) (φ.map (f z)))
    (mem_chart_source Euc4 (φ.map (f z)))
  have hcd := contMDiffAt_iff_contDiffAt.mp
    (he.comp (f z) (φ.smooth.contMDiffAt (isOpen_ball.mem_nhds hz)))
  rw [show e ∘ φ.map ∘ f = (e ∘ φ.map) ∘ f from rfl,
    fderiv_comp z (hcd.differentiableAt (by simp)) (hf.differentiableAt (by simp))]
  exact (φ.regular _ hz).comp hBij

private theorem ModelBallChart.image_inter (φ : ModelBallChart M) {s t : Set Euc4}
    (hs : s ⊆ modelBall) (ht : t ⊆ modelBall) :
    φ.map '' s ∩ φ.map '' t = φ.map '' (s ∩ t) := by
  refine subset_antisymm ?_ (image_inter_subset _ _ _)
  rintro y ⟨⟨x, hx, rfl⟩, ⟨x', hx', heq⟩⟩
  exact ⟨x, ⟨hx, φ.injective (ht hx') (hs hx) heq ▸ hx'⟩, rfl⟩

private theorem ModelBallChart.image_disjoint (φ : ModelBallChart M) {s t : Set Euc4}
    (hs : s ⊆ modelBall) (ht : t ⊆ modelBall) (h : Disjoint s t) :
    Disjoint (φ.map '' s) (φ.map '' t) := by
  rw [Set.disjoint_iff_inter_eq_empty, φ.image_inter hs ht, Set.disjoint_iff_inter_eq_empty.mp h,
    image_empty]

private theorem ModelBallChart.trace (φ : ModelBallChart M) {s : Set Euc4}
    (hs : s ⊆ modelBall) (hComp : IsCompact s) (hTrace : IsSmooth2DTrace s) :
    IsSmooth2DTrace (φ.map '' s) := by
  intro e he L _ hL
  obtain ⟨m, u, f, hd, hc⟩ := hTrace (chartAt Euc4 (0 : Euc4)) (chart_mem_atlas _ _) s hComp
    (by simp [chartAt_self_eq])
  simp only [chartAt_self_eq, OpenPartialHomeomorph.refl_apply, inter_self] at hc
  let U := fun j => u j ∩ f j ⁻¹' (modelBall ∩ φ.map ⁻¹' e.source)
  refine ⟨m, U, fun j => e ∘ φ.map ∘ f j, fun j => ?_, ?_⟩
  · have hcd : ContDiffOn ℝ ∞ (e ∘ φ.map) (modelBall ∩ φ.map ⁻¹' e.source) :=
      contMDiffOn_iff_contDiffOn.mp
        ((contMDiffOn_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas he)).comp
          (φ.smooth.mono inter_subset_left) inter_subset_right)
    exact (hcd.differentiableOn (by simp)).comp ((hd j).mono inter_subset_left) inter_subset_right
  · rintro _ ⟨_, ⟨⟨x, hx, rfl⟩, hxL⟩, rfl⟩
    obtain ⟨j, z, hz, rfl⟩ := mem_iUnion.mp (hc ⟨x, hx, rfl⟩)
    exact mem_iUnion.mpr ⟨j, z, ⟨hz, hs hx, hL hxL⟩, rfl⟩

private def ModelBallChart.boundary (φ : ModelBallChart M) (b : FramedDiskBoundary Euc4 ∅)
    (hb : Set.range b.map ⊆ modelBall) : FramedDiskBoundary M ∅ where
  map := φ.map ∘ b.map
  isEmbedding := by
    let f : modelBall → M := fun x => φ.map x
    have hOpen : IsOpenMap f := by
      intro V hV
      obtain ⟨W, hW, rfl⟩ := isOpen_induced_iff.mp hV
      rw [show f '' (Subtype.val ⁻¹' W) = φ.map '' (W ∩ modelBall) by
        ext y
        constructor
        · rintro ⟨x, hx, rfl⟩
          exact ⟨x.1, ⟨hx, x.2⟩, rfl⟩
        · rintro ⟨x, ⟨hx, hb⟩, rfl⟩
          exact ⟨⟨x, hb⟩, hx, rfl⟩]
      exact isOpen_image_of_contMDiffOn_bijective_fderiv isOpen_ball φ.smooth φ.regular
        (hW.inter isOpen_ball) inter_subset_right
    have hf : IsEmbedding f :=
      (IsOpenEmbedding.of_continuous_injective_isOpenMap (φ.smooth.continuousOn.domRestrict)
        (fun x y h => Subtype.ext (φ.injective x.2 y.2 h)) hOpen).isEmbedding
    exact hf.comp (b.isEmbedding.codRestrict (s := modelBall) fun x => hb ⟨x, rfl⟩)
  disjoint_obstacle := disjoint_empty _

private def ModelBallChart.stage (φ : ModelBallChart M) {b : FramedDiskBoundary Euc4 ∅}
    (S : SmoothModelSurfaceStage4D b) (hS : S.toThickened.thickening ⊆ modelBall) :
    SmoothModelSurfaceStage4D (φ.boundary b (S.toThickened.bdry_subset.trans hS)) := by
  let T := S.toThickened
  have hBase : S.baseMap '' (handleToEuc4 '' puncturedDiscBase T.genus S.genus_pos) ⊆
      T.thickening := by rw [S.thickening_eq]; exact subset_union_left
  have hTor (j : Fin T.genus) : S.torusMap j '' modelPuncturedTorus4D ⊆ T.thickening := by
    rw [S.thickening_eq]
    exact (subset_iUnion (fun j => S.torusMap j '' modelPuncturedTorus4D) j).trans subset_union_right
  have hBdry (j : Fin T.genus) : Set.range (T.basisA j).map ⊆ modelBall :=
    (T.basisA_subset j).trans hS
  have hBdry' (j : Fin T.genus) : Set.range (T.basisB j).map ⊆ modelBall :=
    (T.basisB_subset j).trans hS
  have hBasis (i : Fin T.genus ⊕ Fin T.genus) :
      Set.range (Sum.elim T.basisA T.basisB i).map ⊆ modelBall := by
    cases i
    · apply hBdry
    · apply hBdry'
  refine {
    toThickened := {
      genus := T.genus
      thickening := φ.map '' T.thickening
      isCompact_thickening := T.isCompact_thickening.image_of_continuousOn (φ.smooth.continuousOn.mono hS)
      disjoint_K := disjoint_empty _
      bdry_subset := by rw [ModelBallChart.boundary, range_comp]; exact image_mono T.bdry_subset
      intSet := φ.map '' T.intSet
      isOpen_intSet := isOpen_image_of_contMDiffOn_bijective_fderiv isOpen_ball φ.smooth φ.regular
        T.isOpen_intSet (T.intSet_subset.trans hS)
      intSet_subset := image_mono T.intSet_subset
      coreSurface := φ.map '' T.coreSurface
      isCompact_coreSurface := T.isCompact_coreSurface.image_of_continuousOn
        (φ.smooth.continuousOn.mono (T.coreSurface_subset.trans hS))
      coreSurface_subset := image_mono T.coreSurface_subset
      isSmooth2DTrace_core := φ.trace (T.coreSurface_subset.trans hS) T.isCompact_coreSurface T.isSmooth2DTrace_core
      core_bdry_subset := by
        rintro _ ⟨z, _, rfl⟩
        exact ⟨_, T.core_bdry_subset ⟨z, mem_univ _, rfl⟩, rfl⟩
      basisA := fun j => φ.boundary (T.basisA j) (hBdry j)
      basisB := fun j => φ.boundary (T.basisB j) (hBdry' j)
      basisA_subset := fun j => by
        rw [ModelBallChart.boundary, range_comp]
        exact image_mono (T.basisA_subset j)
      basisB_subset := fun j => by
        rw [ModelBallChart.boundary, range_comp]
        exact image_mono (T.basisB_subset j)
      basis_pairwiseDisjoint := by
        intro i j hij
        have hOld : Disjoint (Set.range (Sum.elim T.basisA T.basisB i).map)
            (Set.range (Sum.elim T.basisA T.basisB j).map) := by
          have h := T.basis_pairwiseDisjoint hij
          cases i <;> cases j <;> exact h
        have h := φ.image_disjoint (hBasis i) (hBasis j) hOld
        cases i <;> cases j <;>
          simpa only [ModelBallChart.boundary, range_comp, Sum.elim_inl, Sum.elim_inr] using h }
    genus_pos := S.genus_pos
    baseMap := φ.map ∘ S.baseMap
    baseOpenDom := S.baseOpenDom ∩ S.baseMap ⁻¹' modelBall
    isOpen_baseOpenDom := S.contMDiffOn_baseMap.continuousOn.isOpen_inter_preimage
      S.isOpen_baseOpenDom isOpen_ball
    contMDiffOn_baseMap := φ.smooth.comp (S.contMDiffOn_baseMap.mono inter_subset_left) inter_subset_right
    bij_fderiv_baseMap := fun z hz => φ.comp_regular
      (contMDiffAt_iff_contDiffAt.mp (S.contMDiffOn_baseMap.contMDiffAt (S.isOpen_baseOpenDom.mem_nhds hz.1)))
      hz.2 (by simpa [chartAt_self_eq] using S.bij_fderiv_baseMap z hz.1)
    base_subset_dom := fun z hz => ⟨S.base_subset_dom hz, hS (hBase ⟨z, hz, rfl⟩)⟩
    injOn_base := φ.injective.comp S.injOn_base (fun z hz => hS (hBase ⟨z, hz, rfl⟩))
    agrees_b := fun p => congrArg φ.map (S.agrees_b p)
    torusMap := fun j => φ.map ∘ S.torusMap j
    torusOpenDom := fun j => S.torusOpenDom j ∩ S.torusMap j ⁻¹' modelBall
    isOpen_torusOpenDom := fun j => (S.contMDiffOn_torusMap j).continuousOn.isOpen_inter_preimage
      (S.isOpen_torusOpenDom j) isOpen_ball
    contMDiffOn_torusMap := fun j =>
      φ.smooth.comp ((S.contMDiffOn_torusMap j).mono inter_subset_left) inter_subset_right
    bij_fderiv_torusMap := fun j z hz => φ.comp_regular
      (contMDiffAt_iff_contDiffAt.mp ((S.contMDiffOn_torusMap j).contMDiffAt
        ((S.isOpen_torusOpenDom j).mem_nhds hz.1))) hz.2
      (by simpa [chartAt_self_eq] using S.bij_fderiv_torusMap j z hz.1)
    torus_subset_dom := fun j z hz => ⟨S.torus_subset_dom j hz, hS (hTor j ⟨z, hz, rfl⟩)⟩
    injOn_torus := fun j => φ.injective.comp (S.injOn_torus j) (fun z hz => hS (hTor j ⟨z, hz, rfl⟩))
    torus_pw_disjoint := fun i j hij => by
      simpa only [← image_comp] using φ.image_disjoint ((hTor i).trans hS) ((hTor j).trans hS)
        (S.torus_pw_disjoint hij)
    seamParam := S.seamParam
    seam_glue := fun j p => congrArg φ.map (S.seam_glue j p)
    base_inter_torus := fun j => by
      simp only [image_comp, φ.image_inter (hBase.trans hS) ((hTor j).trans hS)]
      exact congrArg (φ.map '' ·) (S.base_inter_torus j)
    thickening_eq := by
      simp only [image_comp, T, S.thickening_eq, image_union, image_iUnion]
    intSet_eq := by
      simp only [image_comp, T, S.intSet_eq, image_union, image_iUnion]
    coreSurface_eq := by
      simp only [image_comp, T, S.coreSurface_eq, image_union, image_iUnion]
    basisA_subset_bdry := ?_
    basisB_subset_bdry := ?_
    basisA_eq := fun j p => congrArg φ.map (S.basisA_eq j p)
    basisB_eq := fun j p => congrArg φ.map (S.basisB_eq j p) }
  · intro j
    change Set.range (φ.map ∘ (T.basisA j).map) ⊆
      ((φ.map ∘ S.torusMap j) '' modelPuncturedTorus4D) \ (φ.map '' T.intSet)
    rw [range_comp, image_comp]
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨ht, hi⟩ := S.basisA_subset_bdry j hx
    exact ⟨⟨x, ht, rfl⟩, fun ⟨y, hy, heq⟩ =>
      hi (φ.injective (hS (T.intSet_subset hy)) (hBdry j hx) heq ▸ hy)⟩
  · intro j
    change Set.range (φ.map ∘ (T.basisB j).map) ⊆
      ((φ.map ∘ S.torusMap j) '' modelPuncturedTorus4D) \ (φ.map '' T.intSet)
    rw [range_comp, image_comp]
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨ht, hi⟩ := S.basisB_subset_bdry j hx
    exact ⟨⟨x, ht, rfl⟩, fun ⟨y, hy, heq⟩ =>
      hi (φ.injective (hS (T.intSet_subset hy)) (hBdry' j hx) heq ▸ hy)⟩

private theorem ModelBallChart.extend (φ : ModelBallChart M) {s : Set Euc4}
    (hC : IsCompact s) (hs : s ⊆ modelBall) :
    ∃ (V : Set Euc4) (Φ : Euc4 → M), IsOpen V ∧ s ⊆ V ∧
      ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ ∧ EqOn Φ φ.map V := by
  have hC' := hC.insert (0 : Euc4)
  obtain ⟨x, hx, hMax⟩ := hC'.exists_isMaxOn (Set.insert_nonempty _ _)
    (continuous_norm.continuousOn : ContinuousOn (fun z : Euc4 => ‖z‖) _)
  have hxBall : x ∈ modelBall := by
    rcases hx with rfl | hx
    · exact mem_ball_self (by norm_num)
    · exact hs hx
  let R := (‖x‖ + 2) / 2
  have hR : 0 < R := by dsimp [R]; linarith [norm_nonneg x]
  have hxR : ‖x‖ < R := by dsimp [R]; linarith [mem_ball_zero_iff.mp hxBall]
  have hR2 : R < 2 := by dsimp [R]; linarith [mem_ball_zero_iff.mp hxBall]
  let χ : ContDiffBump (0 : Euc4) := ⟨R, 2, hR, hR2⟩
  let F : Euc4 → Euc4 := fun z => χ z • z
  have hF : ContDiff ℝ ∞ F := χ.contDiff.smul contDiff_id
  have hMaps : MapsTo F univ modelBall := by
    intro z _
    by_cases hz : z ∈ modelBall
    · rw [mem_ball_zero_iff, show F z = χ z • z from rfl, norm_smul,
        Real.norm_eq_abs, abs_of_nonneg χ.nonneg]
      exact (mul_le_of_le_one_left (norm_nonneg z) χ.le_one).trans_lt (mem_ball_zero_iff.mp hz)
    · have hzero : χ z = 0 := χ.zero_of_le_dist (by simpa [χ, mem_ball] using hz)
      simp only [F, hzero, zero_smul]
      exact mem_ball_self (by norm_num)
  refine ⟨Metric.ball 0 R, φ.map ∘ F, isOpen_ball, ?_, ?_, ?_⟩
  · exact fun z hz => mem_ball_zero_iff.mpr ((hMax (mem_insert_of_mem _ hz)).trans_lt hxR)
  · exact contMDiffOn_univ.mp (φ.smooth.comp hF.contMDiff.contMDiffOn hMaps)
  · intro z hz
    simp only [Function.comp_apply, F, χ.one_of_mem_closedBall (ball_subset_closedBall hz), one_smul]

private theorem ModelBallChart.exists_cap (φ : ModelBallChart M) {b : FramedDiskBoundary Euc4 ∅}
    (C : SmoothCap4D b) (hC : Set.range C.disc.framing ⊆ modelBall)
    (hb : Set.range b.map ⊆ modelBall) :
    ∃ C' : SmoothCap4D (φ.boundary b hb),
      (∀ p, C'.disc.framing p = φ.map (C.disc.framing p)) ∧
      C'.disc.doublePoints = C.disc.doublePoints := by
  obtain ⟨V, Φ, hV, hRV, hΦ, hEq⟩ := φ.extend (isCompact_range C.disc.framing.continuous) hC
  have hFrame (p : StandardHandle) : (Φ ∘ C.disc.extMap) (handleToEuc4 p) =
      φ.map (C.disc.framing p) := by
    rw [comp_apply, C.disc.extMap_eq]
    exact hEq (hRV ⟨p, rfl⟩)
  let C' : SmoothCap4D (φ.boundary b hb) := {
    disc := {
      framing := ⟨fun p => φ.map (C.disc.framing p),
        φ.smooth.continuousOn.comp_continuous C.disc.framing.continuous (fun p => hC ⟨p, rfl⟩)⟩
      agrees_boundary := fun p => congrArg φ.map (C.disc.agrees_boundary p)
      disjoint_K := disjoint_empty _
      locally_injective := fun p => by
        obtain ⟨U, hU, hInj⟩ := C.disc.locally_injective p
        exact ⟨U, hU, fun x hx y hy heq =>
          hInj hx hy (φ.injective (hC ⟨x, rfl⟩) (hC ⟨y, rfl⟩) heq)⟩
      extMap := Φ ∘ C.disc.extMap
      contMDiff_extMap := hΦ.comp C.disc.contMDiff_extMap
      extMap_eq := hFrame }
    bij_fderiv := fun p => by
      let z := handleToEuc4 p
      have hz : C.disc.extMap z ∈ V := by
        rw [C.disc.extMap_eq p]
        exact hRV ⟨p, rfl⟩
      have hev : Φ ∘ C.disc.extMap =ᶠ[𝓝 z] φ.map ∘ C.disc.extMap := by
        filter_upwards [C.disc.contMDiff_extMap.continuous.continuousAt.preimage_mem_nhds
          (hV.mem_nhds hz)] with x hx
        exact hEq hx
      have he := hev.eq_of_nhds
      change Bijective (fderiv ℝ (chartAt Euc4 ((Φ ∘ C.disc.extMap) z) ∘ Φ ∘ C.disc.extMap) z)
      rw [he, (hev.fun_comp (chartAt Euc4 ((φ.map ∘ C.disc.extMap) z))).fderiv_eq]
      apply φ.comp_regular (contMDiffAt_iff_contDiffAt.mp C.disc.contMDiff_extMap.contMDiffAt)
      · rw [C.disc.extMap_eq p]
        exact hC ⟨p, rfl⟩
      · simpa [chartAt_self_eq] using C.bij_fderiv p
    open_disj_bdy := by
      change Disjoint ((φ.map ∘ C.disc.framing) '' _) (Set.range (φ.map ∘ b.map))
      rw [image_comp, range_comp]
      exact φ.image_disjoint ((image_subset_range _ _).trans hC) hb C.open_disj_bdy }
  refine ⟨C', fun _ => rfl, ?_⟩
  ext p
  change (_ ∧ φ.map (C.disc.core p.1) = φ.map (C.disc.core p.2)) ↔
    (_ ∧ C.disc.core p.1 = C.disc.core p.2)
  exact and_congr_right fun _ => ⟨φ.injective
    (hC (C.disc.toFramedImmersedDisc.range_core_subset ⟨p.1, rfl⟩))
    (hC (C.disc.toFramedImmersedDisc.range_core_subset ⟨p.2, rfl⟩)), congrArg φ.map⟩

private theorem ModelBallChart.exists_heightOne (φ : ModelBallChart M)
    {b : FramedDiskBoundary Euc4 ∅} (G : SmoothModelGrope4D b 1)
    (hG : G.carrier ⊆ modelBall) (hb : Set.range b.map ⊆ modelBall)
    (hFA : ∀ j, (G.childA j).disc.doublePoints.Finite)
    (hFB : ∀ j, (G.childB j).disc.doublePoints.Finite) :
    ∃ G' : SmoothModelGrope4D (φ.boundary b hb) 1,
      G'.bodyCarrier = φ.map '' G.bodyCarrier ∧
      G'.capsCarrier = φ.map '' G.capsCarrier ∧
      G'.openCapsCarrier = φ.map '' G.openCapsCarrier ∧
      (∀ j, (G'.childA j).disc.doublePoints.Finite) ∧
      (∀ j, (G'.childB j).disc.doublePoints.Finite) := by
  have hBody : G.bodyCarrier ⊆ modelBall := subset_union_left.trans hG
  have hS : G.stage.toThickened.thickening ⊆ modelBall := heightOne_body_eq G ▸ hBody
  have hCA (j : Fin G.stage.toThickened.genus) : Set.range (G.childA j).disc.framing ⊆ modelBall :=
    (subset_iUnion (fun i => Set.range (G.childA i).disc.framing) j).trans
      (subset_union_left.trans (subset_union_right.trans hG))
  have hCB (j : Fin G.stage.toThickened.genus) : Set.range (G.childB j).disc.framing ⊆ modelBall :=
    (subset_iUnion (fun i => Set.range (G.childB i).disc.framing) j).trans
      (subset_union_right.trans (subset_union_right.trans hG))
  let S := φ.stage G.stage hS
  choose A hA hDpA using fun j => φ.exists_cap (G.childA j) (hCA j)
    ((G.stage.toThickened.basisA_subset j).trans hS)
  choose B hB hDpB using fun j => φ.exists_cap (G.childB j) (hCB j)
    ((G.stage.toThickened.basisB_subset j).trans hS)
  have hAMap (j : Fin G.stage.toThickened.genus) :
      (A j).disc.framing = (⟨φ.map ∘ (G.childA j).disc.framing,
        φ.smooth.continuousOn.comp_continuous (G.childA j).disc.framing.continuous
          (fun p => hCA j ⟨p, rfl⟩)⟩ : C(StandardHandle, M)) :=
    ContinuousMap.ext (hA j)
  have hBMap (j : Fin G.stage.toThickened.genus) :
      (B j).disc.framing = (⟨φ.map ∘ (G.childB j).disc.framing,
        φ.smooth.continuousOn.comp_continuous (G.childB j).disc.framing.continuous
          (fun p => hCB j ⟨p, rfl⟩)⟩ : C(StandardHandle, M)) :=
    ContinuousMap.ext (hB j)
  have hAOpen (j : Fin G.stage.toThickened.genus) :
      openCap (A j) = φ.map '' openCap (G.childA j) := by
    change (A j).disc.framing '' _ = _
    rw [hAMap j]
    simp only [ContinuousMap.coe_mk, image_comp]
  have hBOpen (j : Fin G.stage.toThickened.genus) :
      openCap (B j) = φ.map '' openCap (G.childB j) := by
    change (B j).disc.framing '' _ = _
    rw [hBMap j]
    simp only [ContinuousMap.coe_mk, image_comp]
  let G' := smoothModelGropeOne_of_basis_caps S A B
    (fun j => by
      show Disjoint (openCap (A j)) (φ.map '' G.stage.toThickened.thickening)
      rw [hAOpen j]
      exact φ.image_disjoint ((image_subset_range _ _).trans (hCA j)) hS
        ((G.child_openCaps_disj_body (.inl j)).mono_right (subset_union_left.trans subset_union_left)))
    (fun j => by
      show Disjoint (openCap (B j)) (φ.map '' G.stage.toThickened.thickening)
      rw [hBOpen j]
      exact φ.image_disjoint ((image_subset_range _ _).trans (hCB j)) hS
        ((G.child_openCaps_disj_body (.inr j)).mono_right (subset_union_left.trans subset_union_left)))
  refine ⟨G', (heightOne_body_eq G').trans (congrArg (φ.map '' ·) (heightOne_body_eq G).symm),
    ?_, ?_, fun j => (hDpA j).symm ▸ hFA j, fun j => (hDpB j).symm ▸ hFB j⟩
  · change (⋃ j, Set.range (A j).disc.framing) ∪ (⋃ j, Set.range (B j).disc.framing) = _
    change _ = φ.map '' ((⋃ j, Set.range (G.childA j).disc.framing) ∪
      (⋃ j, Set.range (G.childB j).disc.framing))
    simp only [hAMap, hBMap, ContinuousMap.coe_mk, range_comp, image_union, image_iUnion]
  · change (⋃ j, openCap (A j)) ∪ (⋃ j, openCap (B j)) = _
    change _ = φ.map '' ((⋃ j, openCap (G.childA j)) ∪ (⋃ j, openCap (G.childB j)))
    simp only [hAOpen, hBOpen, image_union, image_iUnion]

private theorem sphere_sq_coords (x : SphereS2) :
    x.1 0 ^ 2 + x.1 1 ^ 2 + x.1 2 ^ 2 = 1 := by
  have h : ‖(x : Euc 3)‖ ^ 2 = 1 := by rw [mem_sphere_zero_iff_norm.mp x.2, one_pow]
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at h
  simpa [Real.norm_eq_abs, sq_abs] using h

private theorem sphereParam_smooth (x : SphereS2) :
    ContDiff ℝ ∞ (sphereLocalParam4D x) := by
  unfold sphereLocalParam4D
  split_ifs
  · exact contDiff_sphereS2HemispherePlus
  · apply contDiff_sphereS2HemisphereMinus.comp
    apply (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp
    apply contDiff_pi.mpr
    intro i
    fin_cases i
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.neg

private theorem sphereParam_at_coord (x : SphereS2) :
    sphereLocalParam4D x (sphereLocalCoord4D x) = x.1 := by
  have h := sphere_sq_coords x
  unfold sphereLocalParam4D sphereLocalCoord4D
  split_ifs with hx
  · have hd : 0 < 1 + x.1 2 := by linarith
    have hden : 1 + (x.1 0 / (1 + x.1 2)) ^ 2 + (x.1 1 / (1 + x.1 2)) ^ 2 =
        2 / (1 + x.1 2) := by
      field_simp [hd.ne']; nlinarith
    ext i
    fin_cases i <;> simp [sphereS2HemispherePlus, stereoDenom] <;> rw [hden]
    all_goals field_simp [hd.ne']
    all_goals nlinarith
  · have hd : 0 < 1 - x.1 2 := by linarith
    have hden : 1 + (x.1 0 / (1 - x.1 2)) ^ 2 + (x.1 1 / (1 - x.1 2)) ^ 2 =
        2 / (1 - x.1 2) := by
      field_simp [hd.ne']; nlinarith
    ext i
    fin_cases i <;> simp [sphereS2HemisphereMinusOriented, sphereS2HemisphereMinus, stereoDenom] <;> rw [hden]
    all_goals field_simp [hd.ne']
    all_goals nlinarith

private def meridianFraming {M : Type} (f : Euc 3 × Euc2 → M) :
    SphereS2 × ClosedD2 → M :=
  fun p => f (p.1.1, p.2.1)

private theorem ModelBallChart.exists_closure (φ : ModelBallChart M)
    {b : FramedDiskBoundary Euc4 ∅} {S : SmoothModelSurfaceStage4D b} {body : Set Euc4}
    (C : Stage1MeridianClosure S body ∅) (hS : S.toThickened.thickening ⊆ modelBall)
    (hBody : body ⊆ modelBall) (hC : Set.range (meridianFraming C.map) ⊆ modelBall) :
    ∃ C' : Stage1MeridianClosure (φ.stage S hS) (φ.map '' body) ∅,
      Set.range (meridianFraming C'.map) = φ.map '' Set.range (meridianFraming C.map) := by
  have hIncl : Continuous (fun p : SphereS2 × ClosedD2 => (p.1.1, p.2.1)) :=
    (continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd)
  obtain ⟨V, Φ, hV, hVC, hΦ, hEq⟩ := φ.extend
    (isCompact_range (C.smooth.continuous.comp hIncl)) hC
  have hFrame : meridianFraming (Φ ∘ C.map) = φ.map ∘ meridianFraming C.map :=
    funext fun p => hEq (hVC ⟨p, rfl⟩)
  let C' : Stage1MeridianClosure (φ.stage S hS) (φ.map '' body) ∅ := {
    center := C.center
    radius := C.radius
    radius_pos := C.radius_pos
    center_small := C.center_small
    puncture_clearance := C.puncture_clearance
    map := Φ ∘ C.map
    smooth := hΦ.comp C.smooth
    regular := fun x v => by
      let f : Euc4 → Euc4 := fun z =>
        C.map (sphereLocalParam4D x (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2)
      let z := euc2ProdToEuc4 (sphereLocalCoord4D x, v.1)
      have hz : f z = C.map (x.1, v.1) := by
        dsimp only [f, z]
        rw [euc4ToEuc2Prod_euc2ProdToEuc4, sphereParam_at_coord]
      have hf : ContDiff ℝ ∞ f := contMDiff_iff_contDiff.mp
        (C.smooth.comp (((sphereParam_smooth x).comp euc4FstCLM.contDiff).prodMk
          euc4SndCLM.contDiff).contMDiff)
      have hev : Φ ∘ f =ᶠ[𝓝 z] φ.map ∘ f := by
        filter_upwards [hf.continuous.continuousAt.preimage_mem_nhds
          (hV.mem_nhds (hz ▸ hVC ⟨(x, v), rfl⟩))] with w hw
        exact hEq hw
      change Bijective (fderiv ℝ (chartAt Euc4 (Φ (C.map (x.1, v.1))) ∘ Φ ∘ f) z)
      rw [← hz, show Φ (f z) = φ.map (f z) from hev.eq_of_nhds,
        (hev.fun_comp (chartAt Euc4 (φ.map (f z)))).fderiv_eq]
      exact φ.comp_regular hf.contDiffAt (hz ▸ hC ⟨(x, v), rfl⟩)
        (by simpa [chartAt_self_eq, f, z] using C.regular x v)
    locally_injective := fun p => by
      obtain ⟨U, hU, hInj⟩ := C.locally_injective p
      refine ⟨U, hU, ?_⟩
      change InjOn (meridianFraming (Φ ∘ C.map)) U
      rw [hFrame]
      exact φ.injective.comp hInj fun q _ => hC ⟨q, rfl⟩
    avoids := disjoint_empty _
    meridian := fun u v hu => by
      have heq := C.meridian u v hu
      let p : SphereS2 × ClosedD2 :=
        (⟨sphereS2HemispherePlus (C.radius • u.1), sphereS2HemispherePlus_mem_sphere _⟩, v)
      change Φ (meridianFraming C.map p) = φ.map (S.baseMap (handleToEuc4 (_, u)))
      exact (hEq (hVC ⟨p, rfl⟩)).trans (congrArg φ.map heq)
    closing := by
      change Disjoint (meridianFraming (Φ ∘ C.map) '' _) (φ.map '' body)
      rw [hFrame, image_comp]
      exact φ.image_disjoint ((image_subset_range _ _).trans hC) hBody C.closing }
  exact ⟨C', by change Set.range (meridianFraming (Φ ∘ C.map)) = _; rw [hFrame, range_comp]⟩

set_option backward.isDefEq.respectTransparency false in
/-- Transport a realized Euclidean height-two grope and its meridian closure through any smooth
regular chart on the radius-two ball. Both carriers are transported exactly. The control map on
the Euclidean pieces is the pullback of the target control map. -/
theorem exists_smoothModelHeight2Grope_and_meridianSphere_in_chart
    {b : FramedDiskBoundary Euc4 ∅} (G : SmoothModelGrope4D b 2)
    (hFin : G.HasFiniteTopCapDoublePoints) (C : Stage1MeridianClosure G.stage G.bodyCarrier ∅)
    (hG : G.carrier ⊆ Metric.ball 0 2)
    (hC : Set.range (fun p : SphereS2 × ClosedD2 => C.map (p.1.1, p.2.1)) ⊆ Metric.ball 0 2)
    (φ : Euc4 → M) (U : Set Euc4) (_hU : IsOpen U) (hBall : Metric.ball 0 2 ⊆ U)
    (hSmooth : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ φ U)
    (hReg : ∀ z ∈ U, Bijective (fderiv ℝ (chartAt Euc4 (φ z) ∘ φ) z))
    (hInj : InjOn φ U)
    (r : M → HalfLine) (ε : ControlRadius)
    (hSmall : HasControlDiameter (r ∘ φ) ε
      (G.carrier ∪ Set.range (fun p : SphereS2 × ClosedD2 => C.map (p.1.1, p.2.1)))) :
    ∃ (b' : FramedDiskBoundary M ∅) (G' : SmoothModelGrope4D b' 2)
      (hFin' : G'.HasFiniteTopCapDoublePoints) (_C' : Stage1MeridianClosure G'.stage G'.bodyCarrier ∅)
      (S' : CInfFramedSphere M ∅),
      b'.map = φ ∘ b.map ∧
      G'.carrier = φ '' G.carrier ∧
      IsTransverseFramedSphereToStage1 (G'.toSmoothModelHeight2Grope4D hFin') S' ∧
      Set.range S'.framing = φ '' Set.range (fun p : SphereS2 × ClosedD2 => C.map (p.1.1, p.2.1)) ∧
      HasControlDiameter r ε (G'.carrier ∪ Set.range S'.framing) := by
  classical
  let Ψ : ModelBallChart M := ⟨φ, hSmooth.mono hBall, fun z hz => hReg z (hBall hz), hInj.mono hBall⟩
  have hBody : G.bodyCarrier ⊆ modelBall := subset_union_left.trans hG
  have hS : G.stage.toThickened.thickening ⊆ modelBall :=
    (subset_union_left.trans subset_union_left).trans hBody
  have hBodA (j : Fin G.stage.toThickened.genus) : (SmoothModelGrope4D.bodyCarrier (h := 1) (G.childA j)) ⊆ G.bodyCarrier :=
    (subset_iUnion (fun i => (SmoothModelGrope4D.bodyCarrier (h := 1) (G.childA i))) j).trans
      (subset_union_right.trans subset_union_left)
  have hBodB (j : Fin G.stage.toThickened.genus) : (SmoothModelGrope4D.bodyCarrier (h := 1) (G.childB j)) ⊆ G.bodyCarrier :=
    (subset_iUnion (fun i => (SmoothModelGrope4D.bodyCarrier (h := 1) (G.childB i))) j).trans subset_union_right
  have hBranchA (j : Fin G.stage.toThickened.genus) : (SmoothModelGrope4D.carrier (h := 1) (G.childA j)) ⊆ modelBall :=
    union_subset ((hBodA j).trans hBody)
      ((subset_iUnion (fun i => (SmoothModelGrope4D.capsCarrier (h := 1) (G.childA i))) j).trans
        (subset_union_left.trans (subset_union_right.trans hG)))
  have hBranchB (j : Fin G.stage.toThickened.genus) : (SmoothModelGrope4D.carrier (h := 1) (G.childB j)) ⊆ modelBall :=
    union_subset ((hBodB j).trans hBody)
      ((subset_iUnion (fun i => (SmoothModelGrope4D.capsCarrier (h := 1) (G.childB i))) j).trans
        (subset_union_right.trans (subset_union_right.trans hG)))
  let S := Ψ.stage G.stage hS
  choose A hAB hAC hAO hAAA hAAB using fun j => Ψ.exists_heightOne (G.childA j) (hBranchA j)
    ((G.stage.toThickened.basisA_subset j).trans hS) (hFin.1 j) (hFin.2.1 j)
  choose B hBB hBC hBO hBBA hBBB using fun j => Ψ.exists_heightOne (G.childB j) (hBranchB j)
    ((G.stage.toThickened.basisB_subset j).trans hS) (hFin.2.2.1 j) (hFin.2.2.2 j)
  have hThick : S.toThickened.thickening = φ '' G.stage.toThickened.thickening := rfl
  have hSeamA (j : Fin G.stage.toThickened.genus) :
      Set.range (S.toThickened.basisA j).map = φ '' Set.range (G.stage.toThickened.basisA j).map :=
    range_comp φ _
  have hSeamB (j : Fin G.stage.toThickened.genus) :
      Set.range (S.toThickened.basisB j).map = φ '' Set.range (G.stage.toThickened.basisB j).map :=
    range_comp φ _
  let oldBody (i : Fin G.stage.toThickened.genus ⊕ Fin G.stage.toThickened.genus) :=
    Sum.elim (fun j => SmoothModelGrope4D.bodyCarrier (h := 1) (G.childA j))
      (fun j => SmoothModelGrope4D.bodyCarrier (h := 1) (G.childB j)) i
  let oldOpenCaps (i : Fin G.stage.toThickened.genus ⊕ Fin G.stage.toThickened.genus) :=
    Sum.elim (fun j => SmoothModelGrope4D.openCapsCarrier (h := 1) (G.childA j))
      (fun j => SmoothModelGrope4D.openCapsCarrier (h := 1) (G.childB j)) i
  have hOldBody (i : Fin G.stage.toThickened.genus ⊕ Fin G.stage.toThickened.genus) :
      oldBody i ⊆ modelBall := by
    cases i with
    | inl j => exact (hBodA j).trans hBody
    | inr j => exact (hBodB j).trans hBody
  have hOldOpen (i : Fin G.stage.toThickened.genus ⊕ Fin G.stage.toThickened.genus) :
      oldOpenCaps i ⊆ modelBall := by
    cases i with
    | inl j =>
      exact (heightOne_openCaps_subset_caps (G.childA j)).trans (subset_union_right.trans (hBranchA j))
    | inr j =>
      exact (heightOne_openCaps_subset_caps (G.childB j)).trans (subset_union_right.trans (hBranchB j))
  have hImageB (i : Fin G.stage.toThickened.genus ⊕ Fin G.stage.toThickened.genus) :
      Sum.elim (fun j => (A j).bodyCarrier) (fun j => (B j).bodyCarrier) i = φ '' oldBody i := by
    cases i with
    | inl j => exact hAB j
    | inr j => exact hBB j
  have hImageO (i : Fin G.stage.toThickened.genus ⊕ Fin G.stage.toThickened.genus) :
      Sum.elim (fun j => (A j).openCapsCarrier) (fun j => (B j).openCapsCarrier) i =
        φ '' oldOpenCaps i := by
    cases i with
    | inl j => exact hAO j
    | inr j => exact hBO j
  have hWholeBody : S.toThickened.thickening ∪ (⋃ j, (A j).bodyCarrier) ∪
      (⋃ j, (B j).bodyCarrier) = φ '' G.bodyCarrier := by
    change _ = φ '' (G.stage.toThickened.thickening ∪
      (⋃ j, SmoothModelGrope4D.bodyCarrier (h := 1) (G.childA j)) ∪
      (⋃ j, SmoothModelGrope4D.bodyCarrier (h := 1) (G.childB j)))
    simp only [hThick, hAB, hBB, image_union, image_iUnion]
    rfl
  have hAttachA (j : Fin G.stage.toThickened.genus) :
      (A j).bodyCarrier ∩ S.toThickened.thickening = Set.range (S.toThickened.basisA j).map := calc
    _ = φ '' ((SmoothModelGrope4D.bodyCarrier (h := 1) (G.childA j)) ∩ G.stage.toThickened.thickening) :=
      (congrArg₂ (· ∩ ·) (hAB j) hThick).trans (Ψ.image_inter ((hBodA j).trans hBody) hS)
    _ = _ := (congrArg (φ '' ·) (G.childA_inter_stage j)).trans (hSeamA j).symm
  have hAttachB (j : Fin G.stage.toThickened.genus) :
      (B j).bodyCarrier ∩ S.toThickened.thickening = Set.range (S.toThickened.basisB j).map := calc
    _ = φ '' ((SmoothModelGrope4D.bodyCarrier (h := 1) (G.childB j)) ∩ G.stage.toThickened.thickening) :=
      (congrArg₂ (· ∩ ·) (hBB j) hThick).trans (Ψ.image_inter ((hBodB j).trans hBody) hS)
    _ = _ := (congrArg (φ '' ·) (G.childB_inter_stage j)).trans (hSeamB j).symm
  let R : Stage2BasisAttachments S := {
    A := A
    B := B
    seamA := hAttachA
    seamB := hAttachB
    branchBodiesDisjoint := fun i j hij => by
      change Disjoint (Sum.elim (fun j => (A j).bodyCarrier) (fun j => (B j).bodyCarrier) i)
        (Sum.elim (fun j => (A j).bodyCarrier) (fun j => (B j).bodyCarrier) j)
      rw [hImageB i, hImageB j]
      exact Ψ.image_disjoint (hOldBody i) (hOldBody j) (G.child_body_pw hij)
    openCapsAvoidBody := fun i => by
      change Disjoint (Sum.elim (fun j => (A j).openCapsCarrier) (fun j => (B j).openCapsCarrier) i)
        (S.toThickened.thickening ∪ (⋃ j, (A j).bodyCarrier) ∪ (⋃ j, (B j).bodyCarrier))
      rw [hImageO i, hWholeBody]
      exact Ψ.image_disjoint (hOldOpen i) hBody (G.child_openCaps_disj_body i)
    finiteAA := hAAA
    finiteAB := hAAB
    finiteBA := hBBA
    finiteBB := hBBB }
  let G' := R.grope
  let hFin' := R.finiteTopCapDoublePoints
  have hG'Body : G'.bodyCarrier = φ '' G.bodyCarrier := hWholeBody
  have hCar : G'.carrier = φ '' G.carrier := by
    change G'.bodyCarrier ∪ ((⋃ j, (A j).capsCarrier) ∪ (⋃ j, (B j).capsCarrier)) =
      φ '' (G.bodyCarrier ∪
        ((⋃ j, SmoothModelGrope4D.capsCarrier (h := 1) (G.childA j)) ∪
          (⋃ j, SmoothModelGrope4D.capsCarrier (h := 1) (G.childB j))))
    simp only [hG'Body, hAC, hBC, image_union, image_iUnion]
    rfl
  obtain ⟨C', hC'⟩ := Ψ.exists_closure C hS hBody hC
  let hC'' : Stage1MeridianClosure G'.stage G'.bodyCarrier ∅ :=
    hG'Body.symm ▸ (show Stage1MeridianClosure G'.stage (φ '' G.bodyCarrier) ∅ from C')
  obtain ⟨S', hTrans, hRange⟩ := hC''.exists_sphere G' hFin'
  have hR : Set.range S'.framing =
      φ '' Set.range (fun p : SphereS2 × ClosedD2 => C.map (p.1.1, p.2.1)) := by
    refine hRange.trans ?_
    have hTransport (D : Set M) (hD : D = φ '' G.bodyCarrier) :
        Set.range (meridianFraming (hD.symm ▸ C' : Stage1MeridianClosure S D ∅).map) =
          φ '' Set.range (meridianFraming C.map) := by
      subst D
      exact hC'
    exact hTransport _ hG'Body
  exact ⟨_, G', hFin', hC'', S', rfl, hCar, hTrans, hR,
    by
      rw [hCar, hR, ← image_union]
      rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
      exact hSmall x hx y hy⟩

end Chart

section Tubing

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
variable {r : M → HalfLine} {δ_geom δ_out η_fill : ControlRadius} {K K₀ : Set M} {ι : Type}
variable {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}

/-- Glue supplied smooth punctured-torus charts to a punctured framed disc. The punctured
disc may use a smaller obstacle than the output, so the removed regions can contain
intersections with the output obstacle. The retained disc and the charts are controlled
in a common set, which gives the diameter estimate on their actual union. -/
theorem prop16_2_stage1_from_ambient_tubing
    (OG : TwoScaleProp16_1Output P δ_out η_fill) (k : OG.κ)
    {b₀ : FramedDiskBoundary M K₀} (D : SmoothCap4D b₀)
    (hBoundary : b₀.map = (OG.b_W k).map)
    {g : ℕ} (hg : 1 ≤ g) (u : Fin g → Euc2) (δ : Fin g → ℝ)
    (hδ : ∀ j, 0 < δ j) (hu : ∀ j, ‖u j‖ + δ j < 1)
    (hSep : Pairwise fun i j => δ i + δ j < ‖u i - u j‖)
    (t : Fin g → Euc4 → M) (V : Fin g → Set Euc4)
    (hV : ∀ j, IsOpen (V j))
    (hSmooth : ∀ j, ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (t j) (V j))
    (hReg : ∀ j z, z ∈ V j → Bijective (fderiv ℝ (chartAt Euc4 (t j z) ∘ t j) z))
    (hDom : ∀ j, modelPuncturedTorus4D ⊆ V j)
    (hInj : ∀ j, InjOn (t j) modelPuncturedTorus4D)
    (hTori : Pairwise (Disjoint on fun j => t j '' modelPuncturedTorus4D))
    (seam : Fin g → (BoundaryS1 ≃ₜ torusPuncturedBdry))
    (hGlue : ∀ (j : Fin g) (p : attachingRegion),
      D.disc.framing (⟨u j + δ j • (p.1.1 : Euc2), by
        rw [mem_closedBall_zero_iff]
        calc
          ‖u j + δ j • (p.1.1 : Euc2)‖ ≤ ‖u j‖ + ‖δ j • (p.1.1 : Euc2)‖ := norm_add_le _ _
          _ = ‖u j‖ + δ j := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hδ j), mem_sphere_zero_iff_norm.mp p.2, mul_one]
          _ ≤ 1 := (hu j).le⟩, p.1.2) =
      t j (torusThickMap (seam j ⟨p.1.1.1, p.2⟩).1.1.1
        (seam j ⟨p.1.1.1, p.2⟩).1.2.1 p.1.2.1))
    (hInter : ∀ j,
      (D.disc.framing '' {p : StandardHandle | ∀ l, δ l ≤ ‖(p.1 : Euc2) - u l‖}) ∩
        (t j '' modelPuncturedTorus4D) =
          D.disc.framing '' {p : StandardHandle | ‖(p.1 : Euc2) - u j‖ = δ j})
    (hSeamOpen : ∀ (j : Fin g) (p : StandardHandle),
      ‖(p.1 : Euc2) - u j‖ = δ j → (p.2 : Euc2) ∈ OpenD2 →
      ∃ W : Set M, IsOpen W ∧ D.disc.framing p ∈ W ∧
        W ⊆ D.disc.framing '' (handleInterior ∩
          {q : StandardHandle | ∀ l, δ l < ‖(q.1 : Euc2) - u l‖}) ∪
          (t j '' modelPuncturedTorus4DInt) ∪
          D.disc.framing '' ({q : StandardHandle | ‖(q.1 : Euc2) - u j‖ = δ j} ∩
            {q : StandardHandle | (q.2 : Euc2) ∈ OpenD2}))
    (hBaseInj : InjOn D.disc.framing {p : StandardHandle | ∀ j, δ j ≤ ‖(p.1 : Euc2) - u j‖})
    (hKeep : (OG.outerCollar k).collarMap '' outerCollarInnerOpen ⊆
      D.disc.framing '' (handleInterior ∩
        {p : StandardHandle | ∀ j, δ j < ‖(p.1 : Euc2) - u j‖}))
    (N : Set M)
    (hBaseN : D.disc.framing '' {p : StandardHandle | ∀ j, δ j ≤ ‖(p.1 : Euc2) - u j‖} ⊆ N)
    (hTorusN : ∀ j, t j '' modelPuncturedTorus4D ⊆ N)
    (hAvoid : Disjoint N OG.obstacleW)
    (hForeign : ∀ l, k ≠ l → Disjoint N (Set.range (OG.outerCollar l).collarMap))
    (ε : ControlRadius) (hSmall : HasControlDiameter r ε N) :
    ∃ T : Stage1PuncturedTubing (OG.b_W k) ((OG.outerCollar k).collarMap '' outerCollarInnerOpen),
      T.F = D.disc.extMap ∧
      (OG.outerCollar k).collarMap '' outerCollarInnerOpen ⊆ T.stage.openPuncturedBase ∧
      T.stage.toThickened.thickening ⊆ N ∧
      Disjoint T.stage.toThickened.thickening OG.obstacleW ∧
      (∀ l, k ≠ l → Disjoint T.stage.toThickened.thickening (Set.range (OG.outerCollar l).collarMap)) ∧
      HasControlDiameter r ε T.stage.toThickened.thickening := by
  obtain ⟨U, hU, hHandle, hBij⟩ := D.exists_open_bij_fderiv
  have hFrame (s : Set StandardHandle) : D.disc.extMap '' (handleToEuc4 '' s) = D.disc.framing '' s := by
    rw [image_image]
    exact congrArg (· '' s) (funext D.disc.extMap_eq)
  let T : Stage1PuncturedTubing (OG.b_W k) ((OG.outerCollar k).collarMap '' outerCollarInnerOpen) := {
    g := g
    hg := hg
    u := u
    δ := δ
    hδ0 := hδ
    hu_in := hu
    hu_disj := hSep
    F := D.disc.extMap
    UF := U
    hUF_open := hU
    hF_cd := D.disc.contMDiff_extMap.contMDiffOn
    hF_bij := hBij
    hF_dom := by
      rintro _ ⟨p, _, rfl⟩
      apply hHandle
      change ‖(euc4ToEuc2Prod (handleToEuc4 p)).1‖ ≤ 1 ∧
        ‖(euc4ToEuc2Prod (handleToEuc4 p)).2‖ ≤ 1
      simpa only [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using
        And.intro (mem_closedBall_zero_iff.mp p.1.2) (mem_closedBall_zero_iff.mp p.2.2)
    hF_inj := by
      rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ heq
      exact congrArg handleToEuc4 (hBaseInj hp hq
        ((D.disc.extMap_eq p).symm.trans (heq.trans (D.disc.extMap_eq q))))
    hF_K := by rw [hFrame]; exact hAvoid.mono_left hBaseN
    hF_b := fun p => (D.disc.extMap_eq p.1).trans ((D.disc.agrees_boundary p).trans (congrFun hBoundary p))
    torusMap := t
    torusOpenDom := V
    htor_open := hV
    htor_cd := hSmooth
    htor_bij := hReg
    htor_dom := hDom
    htor_inj := hInj
    htor_pw := hTori
    htor_K := fun j => hAvoid.mono_left (hTorusN j)
    seamParam := seam
    hseam_glue := fun j p => (D.disc.extMap_eq _).trans (hGlue j p)
    hbase_inter_torus := fun j => by simpa only [hFrame] using hInter j
    hseam_open := fun j p hp hv => by
      simpa only [D.disc.extMap_eq, hFrame] using hSeamOpen j p hp hv
    preserves := by simpa only [hFrame] using hKeep }
  have hTN : T.stage.toThickened.thickening ⊆ N := by
    rw [T.stage_thickening_eq]
    change D.disc.extMap '' (handleToEuc4 '' _) ∪ (⋃ j, t j '' modelPuncturedTorus4D) ⊆ N
    rw [hFrame]
    exact union_subset hBaseN (iUnion_subset hTorusN)
  exact ⟨T, rfl, T.protected_subset_openPuncturedBase, hTN, hAvoid.mono_left hTN,
    fun l hkl => (hForeign l hkl).mono_left hTN, hSmall.mono hTN⟩

end Tubing

section MeridianGluing

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M]
  [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
variable {K K_ext body : Set M} {b : FramedDiskBoundary M K}

private def meridianHeight (ρ : ℝ) : ℝ := (1 - ρ ^ 2) / (1 + ρ ^ 2)

private theorem hemispherePlus_height (w : Euc2) :
    sphereS2HemispherePlus w 2 = meridianHeight ‖w‖ := by
  rw [meridianHeight, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp only [Real.norm_eq_abs, sq_abs, sphereS2HemispherePlus, stereoDenom,
    Matrix.cons_val]
  ring

private theorem meridianHeight_le_iff {ρ t : ℝ} (hρ : 0 ≤ ρ) (ht : 0 ≤ t) :
    meridianHeight ρ ≤ meridianHeight t ↔ t ≤ ρ := by
  unfold meridianHeight
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  constructor
  · intro h
    by_contra! hz
    have hs := pow_lt_pow_left₀ hz hρ (by decide : 2 ≠ 0)
    nlinarith only [h, hs]
  · intro h
    have hs := pow_le_pow_left₀ ht h 2
    nlinarith only [hs]

private theorem mem_meridian_patch_iff {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1) (x : SphereS2) :
    x.1 ∈ (fun u : ClosedD2 => sphereS2HemispherePlus (ρ • u.1)) '' univ ↔
      meridianHeight ρ ≤ x.1 2 := by
  constructor
  · rintro ⟨u, -, hu⟩
    rw [← hu, hemispherePlus_height]
    apply (meridianHeight_le_iff hρ.le (norm_nonneg _)).2
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hρ]
    exact mul_le_of_le_one_right hρ.le (mem_closedBall_zero_iff.mp u.2)
  · intro hx
    have hHeight : 0 ≤ meridianHeight ρ := by
      unfold meridianHeight
      exact div_nonneg (by nlinarith [pow_lt_pow_left₀ hρ1 hρ.le (by decide : 2 ≠ 0)])
        (by positivity)
    have hx' : 0 ≤ x.1 2 := hHeight.trans hx
    have hParam : sphereS2HemispherePlus (sphereLocalCoord4D x) = x.1 := by
      have hp := sphereParam_at_coord x
      rwa [sphereLocalParam4D, ite_eq_left hx'] at hp
    have hn : ‖sphereLocalCoord4D x‖ ≤ ρ := by
      apply (meridianHeight_le_iff hρ.le (norm_nonneg _)).mp
      rwa [← hemispherePlus_height, hParam]
    let u : ClosedD2 := ⟨ρ⁻¹ • sphereLocalCoord4D x, mem_closedBall_zero_iff.mpr (by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hρ)]
      exact (inv_mul_le_iff₀ hρ).2 (by simpa using hn))⟩
    refine ⟨u, mem_univ _, ?_⟩
    change sphereS2HemispherePlus (ρ • u.1) = x.1
    rwa [show ρ • u.1 = sphereLocalCoord4D x by simp [u, smul_smul, hρ.ne']]

private abbrev meridianRegularAt (f : Euc 3 × Euc2 → M) (x : SphereS2) (v : ClosedD2) : Prop :=
  Bijective (fderiv ℝ (chartAt Euc4 (f (x.1, v.1)) ∘ fun z : Euc4 =>
    f (sphereLocalParam4D x (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2))
    (euc2ProdToEuc4 (sphereLocalCoord4D x, v.1)))

/-- Glue the meridian and closing-disc parametrizations across a collar in stereographic
coordinates. The equality on the ambient open overlap supplies the global extension required
by `Stage1MeridianClosure`. This requires compatible ambient extensions of the two pieces. -/
theorem stage1MeridianClosure_of_smooth_closing_disc
    (S : SmoothModelSurfaceStage4D b) (center : ClosedD2) (ρ η : ℝ)
    (hρ : 0 < ρ) (hη : 0 < η) (hSmall : ‖(center : Euc2)‖ + ρ < 1 / 4)
    (hClear : ∀ j : Fin S.toThickened.genus,
      punctureRadius S.toThickened.genus + ρ < ‖(center : Euc2) - punctureCenter S.toThickened.genus j‖)
    (patch close : Euc 3 × Euc2 → M)
    (hPatch : ContMDiff (𝓘(ℝ, Euc 3 × Euc2)) (𝓘(ℝ, Euc4)) ∞ patch)
    (hClose : ContMDiff (𝓘(ℝ, Euc 3 × Euc2)) (𝓘(ℝ, Euc4)) ∞ close)
    (hCollar : ∀ p, meridianHeight ρ - η < p.1 2 → p.1 2 < meridianHeight ρ + η →
      patch p = close p)
    (hMeridian : ∀ (u v : ClosedD2) (hv : center.1 + ρ • v.1 ∈ ClosedD2),
      patch (sphereS2HemispherePlus (ρ • u.1), v.1) =
        S.baseMap (handleToEuc4 (⟨center.1 + ρ • v.1, hv⟩, u)))
    (hPatchReg : ∀ x v, meridianHeight ρ ≤ x.1 2 → meridianRegularAt patch x v)
    (hCloseReg : ∀ x v, x.1 2 < meridianHeight ρ → meridianRegularAt close x v)
    (hPatchInj : ∀ p : SphereS2 × ClosedD2, meridianHeight ρ ≤ p.1.1 2 →
      ∃ W ∈ 𝓝 p, InjOn (meridianFraming patch) W)
    (hCloseInj : ∀ p : SphereS2 × ClosedD2, p.1.1 2 < meridianHeight ρ →
      ∃ W ∈ 𝓝 p, InjOn (meridianFraming close) W)
    (hPatchAvoid : Disjoint (meridianFraming patch '' {p | meridianHeight ρ ≤ p.1.1 2}) K_ext)
    (hCloseAvoid : Disjoint (meridianFraming close '' {p | p.1.1 2 < meridianHeight ρ}) (K_ext ∪ body)) :
    ∃ C : Stage1MeridianClosure S body K_ext,
      C.center = center ∧ C.radius = ρ ∧
      Set.range (meridianFraming C.map) =
        meridianFraming patch '' {p | meridianHeight ρ ≤ p.1.1 2} ∪
        meridianFraming close '' {p | p.1.1 2 < meridianHeight ρ} := by
  let a := meridianHeight ρ
  let height : Euc 3 × Euc2 → ℝ := fun p => p.1 2
  have hh : Continuous height := (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp continuous_fst
  let F : Euc 3 × Euc2 → M := fun p => if a ≤ height p then patch p else close p
  have hNorth (p : Euc 3 × Euc2) (hp : a - η < height p) : F =ᶠ[𝓝 p] patch := by
    filter_upwards [(isOpen_lt continuous_const hh).mem_nhds hp] with q hq
    by_cases h : a ≤ height q
    · exact ite_eq_left h
    · exact (ite_eq_right h).trans (hCollar q hq (by linarith [lt_of_not_ge h])).symm
  have hSouth (p : Euc 3 × Euc2) (hp : height p < a) : F =ᶠ[𝓝 p] close := by
    filter_upwards [(isOpen_lt hh continuous_const).mem_nhds hp] with q hq
    exact ite_eq_right hq.not_ge
  have hF : ContMDiff (𝓘(ℝ, Euc 3 × Euc2)) (𝓘(ℝ, Euc4)) ∞ F := by
    intro p
    apply ContMDiffAt.contMDiffWithinAt
    by_cases h : a ≤ height p
    · exact hPatch.contMDiffAt.congr_of_eventuallyEq (hNorth p (by linarith))
    · exact hClose.contMDiffAt.congr_of_eventuallyEq (hSouth p (lt_of_not_ge h))
  have hρ1 : ρ < 1 := by linarith [norm_nonneg (center : Euc2)]
  have hIncl : Continuous (fun p : SphereS2 × ClosedD2 => (p.1.1, p.2.1)) :=
    (continuous_subtype_val.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd)
  have hGerm (x : SphereS2) (v : ClosedD2) (H : Euc 3 × Euc2 → M)
      (he : F =ᶠ[𝓝 (x.1, v.1)] H) (hr : meridianRegularAt H x v) :
      meridianRegularAt F x v := by
    let L : Euc4 → Euc 3 × Euc2 := fun z =>
      (sphereLocalParam4D x (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2)
    let z := euc2ProdToEuc4 (sphereLocalCoord4D x, v.1)
    have hz : L z = (x.1, v.1) := by
      dsimp only [L, z]
      rw [euc4ToEuc2Prod_euc2ProdToEuc4, sphereParam_at_coord]
    have hL : Continuous L :=
      ((sphereParam_smooth x).continuous.comp euc4FstCLM.continuous).prodMk euc4SndCLM.continuous
    have he' : F ∘ L =ᶠ[𝓝 z] H ∘ L := he.comp_tendsto (hz ▸ hL.continuousAt)
    change Bijective (fderiv ℝ (chartAt Euc4 (F (x.1, v.1)) ∘ F ∘ L) z)
    rw [he.eq_of_nhds, (he'.fun_comp (chartAt Euc4 (H (x.1, v.1)))).fderiv_eq]
    exact hr
  have hUseInj (p : SphereS2 × ClosedD2) (H : Euc 3 × Euc2 → M)
      (he : F =ᶠ[𝓝 (p.1.1, p.2.1)] H)
      (hi : ∃ W ∈ 𝓝 p, InjOn (meridianFraming H) W) :
      ∃ W ∈ 𝓝 p, InjOn (meridianFraming F) W := by
    obtain ⟨W, hW, hi⟩ := hi
    have hEq : ∀ᶠ q in 𝓝 p, meridianFraming F q = meridianFraming H q :=
      hIncl.continuousAt he
    refine ⟨W ∩ {q | meridianFraming F q = meridianFraming H q},
      inter_mem hW hEq, fun x hx y hy heq => hi hx.1 hy.1 (hx.2.symm.trans (heq.trans hy.2))⟩
  have hRange : Set.range (meridianFraming F) =
      meridianFraming patch '' {p | a ≤ p.1.1 2} ∪ meridianFraming close '' {p | p.1.1 2 < a} := by
    ext y
    constructor
    · rintro ⟨p, rfl⟩
      by_cases hp : a ≤ p.1.1 2
      · exact Or.inl ⟨p, hp, (ite_eq_left hp).symm⟩
      · exact Or.inr ⟨p, lt_of_not_ge hp, (ite_eq_right hp).symm⟩
    · rintro (⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩)
      · exact ⟨p, ite_eq_left hp⟩
      · exact ⟨p, ite_eq_right hp.not_ge⟩
  let C : Stage1MeridianClosure S body K_ext := {
    center := center
    radius := ρ
    radius_pos := hρ
    center_small := hSmall
    puncture_clearance := hClear
    map := F
    smooth := hF
    regular := fun x v => by
      by_cases hx : a ≤ x.1 2
      · exact hGerm x v patch (hNorth _ (by change a - η < x.1 2; linarith)) (hPatchReg x v hx)
      · exact hGerm x v close (hSouth _ (lt_of_not_ge hx)) (hCloseReg x v (lt_of_not_ge hx))
    locally_injective := fun p => by
      by_cases hp : a ≤ p.1.1 2
      · exact hUseInj p patch (hNorth _ (by change a - η < p.1.1 2; linarith)) (hPatchInj p hp)
      · exact hUseInj p close (hSouth _ (lt_of_not_ge hp)) (hCloseInj p (lt_of_not_ge hp))
    avoids := by
      change Disjoint (Set.range (meridianFraming F)) K_ext
      rw [hRange]
      exact hPatchAvoid.union_left (hCloseAvoid.mono_right subset_union_left)
    meridian := fun u v hv => by
      have hMem := (mem_meridian_patch_iff hρ hρ1
        ⟨sphereS2HemispherePlus (ρ • u.1), sphereS2HemispherePlus_mem_sphere _⟩).1
        ⟨u, mem_univ _, rfl⟩
      exact (ite_eq_left hMem).trans (hMeridian u v hv)
    closing := by
      refine (hCloseAvoid.mono_right subset_union_right).mono_left ?_
      rintro y ⟨p, hp, rfl⟩
      have hp' : p.1.1 2 < a := lt_of_not_ge
        (fun h => hp ((mem_meridian_patch_iff hρ hρ1 p.1).2 h))
      exact ⟨p, hp', (ite_eq_right hp'.not_ge).symm⟩ }
  exact ⟨C, rfl, rfl, hRange⟩

/-- The global extension in the closure interface contracts its core in the ambient manifold. -/
theorem stage1MeridianClosure_core_nullhomotopic {S : SmoothModelSurfaceStage4D b}
    (C : Stage1MeridianClosure S body K_ext) :
    (⟨fun x : SphereS2 => C.map (x.1, 0),
      C.smooth.continuous.comp (continuous_subtype_val.prodMk continuous_const)⟩ :
        C(SphereS2, M)).Nullhomotopic := by
  let F : unitInterval × SphereS2 → Euc 3 × Euc2 := fun p =>
    ((1 - (p.1 : ℝ)) • (p.2 : Euc 3), 0)
  have hF : Continuous F :=
    ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
      (continuous_subtype_val.comp continuous_snd)).prodMk continuous_const
  refine ⟨C.map (0, 0), ⟨{
    toContinuousMap := ⟨C.map ∘ F, C.smooth.continuous.comp hF⟩
    map_zero_left := fun x => by simp [F]
    map_one_left := fun x => by simp [F] }⟩⟩

end MeridianGluing

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.smoothModelGropeOne_of_basis_caps
#print axioms Poincare4DModern.Core.smoothModelGropeOne_of_basis_caps_carrier
#print axioms Poincare4DModern.Core.prop16_2_stage2_from_smooth_caps
#print axioms Poincare4DModern.Core.exists_smoothModelHeight2Grope_and_meridianSphere_in_chart
#print axioms Poincare4DModern.Core.prop16_2_stage1_from_ambient_tubing
#print axioms Poincare4DModern.Core.stage1MeridianClosure_of_smooth_closing_disc
#print axioms Poincare4DModern.Core.stage1MeridianClosure_core_nullhomotopic
#print axioms Poincare4DModern.Core.exists_euclidean_framed_basisB_cap_ball_two
#print axioms Poincare4DModern.Core.exists_genusOne_modelStage_with_framed_basisB_cap_ball_two
