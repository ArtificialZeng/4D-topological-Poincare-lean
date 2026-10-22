import CutTubeTarget
import Composition

/-!
# N4a: the actual cut-level incoming tube (proofs)

The Codex attaching tube (`ActualAttachingProductNeighborhood`, `NativeTubeDiffeomorphs`) is tied to the old scale
`√(2·handleHeight D)` and the old level `c − handleHeight D`. Here the SAME construction is redone at the actual N3 cut
level, from the arbitrary-scale ORIGINAL suppliers:
- the model point `attachingModelPoint three_le_five λ` with `λ = √(2δ)`;
- its exact inverse `attachingModelCoordinates`;
- the C∞ formulas `contDiff_attachingAmbientModel` and `contDiff_attachingModelCoordinates`;
- smoothness through the actual level, `actualFullLevel_contMDiff_iff`;
- transport by the genuine level diffeomorphism `B.maps`, `transportedTubeDiffeomorph`.

The radius is `r = (9/8)·handleRadius D`. The margin `cut_inside` is PROVED from `δ < handleHeight D / 2`.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
open Set Metric Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.ActualMeridianLocalNormalForm
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment DifferentialGeometry.Topology.Morse.ManifoldCellAttachment
open ProperCobordism NativeComparisonTransport CountableMorseSupplier RegularLevelSmoothTransport
open ProperJointHandles AllStrataCommonCut ActualJointRoundingContract HCAllStrataCriticalValueContract
open ControlledAllStrataAttachment ActualJointGlobalRegularFamily NativeJointSuspension
open ProperMorseHandleAttachment ProperMorseHandleCharts ActualMorseLevelSpheres
open ActualRegularMiddleLevelBoundary ActualRegularMiddleLevelSmooth ActualCommonLevelPair RelativeMarkedTrace
open ActualTubeCorrection FiniteCommonCriticalAttachments ActualPointwiseMarkedCrossing
open ActualIndexThreeIncomingMarking ActualTwoCriticalComposition FramedSphereTransport
open ActualSmoothMorseNormalProducts (NormalSphereProduct NormalProductModel NormalBall E2 E3
  normalSphereProduct_val_smooth normalBall_factor_smooth cellBoundary3_factor_smooth
  contDiff_attachingModelCoordinates)

local notation "k3" => ActualSmoothMorseNormalProducts.three_le_five

section Transport
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
attribute [local instance] CappedBoundary.cappedChartedSpace
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ}

theorem toIndexThree_χ {k : ℕ} {hk : k ≤ 5} {c' c : ℝ} (D : MorseChart 5 k hk c' fiveModel g) (hk3 : k = 3)
    (hc : c' = c) : (toIndexThree D hk3 hc).χ = D.χ := by
  subst hk3; subst hc; rfl

theorem toIndexThree_handleRadius {k : ℕ} {hk : k ≤ 5} {c' c : ℝ} (D : MorseChart 5 k hk c' fiveModel g)
    (hk3 : k = 3) (hc : c' = c) : handleRadius (toIndexThree D hk3 hc) = handleRadius D := by
  subst hk3; subst hc; rfl

theorem toIndexThree_handleHeight {k : ℕ} {hk : k ≤ 5} {c' c : ℝ} (D : MorseChart 5 k hk c' fiveModel g)
    (hk3 : k = 3) (hc : c' = c) : handleHeight (toIndexThree D hk3 hc) = handleHeight D := by
  subst hk3; subst hc; rfl
end Transport

/-! ## The cut-level tube, for any index-three chart -/

section Model
variable {c : ℝ} {H X : Type*} [TopologicalSpace H] [TopologicalSpace X] [ChartedSpace H X]
  {I : ModelWithCorners ℝ (MorseModel 5) H} {f : X → ℝ}
variable (D : MorseChart 5 3 k3 c I f) {δ : ℝ}

/-- The cut-level open normal radius. -/
abbrev cutRadius : ℝ := 9/8 * handleRadius D

/-- The cut-level lower level. -/
abbrev CutLevel (δ : ℝ) := {z : X // f z = c - δ}

theorem cutRadius_gt : handleRadius D < cutRadius D := by
  have h := beltNormalRadius_pos D
  show handleRadius D < 9/8 * handleRadius D
  linarith

/-- **The strict margin**: every cut-level tube point lies in the original chart's ball of radius `m/2`. -/
theorem cut_inside (hδ : 0 < δ) (hδE : δ < handleHeight D / 2) (y : E2) (hy : ‖y‖ < cutRadius D)
    (u : CellBoundary 3) :
    morseNorm 5 (attachingModelPoint k3 (Real.sqrt (2*δ)) y u) < min D.R D.smoothRadius / 2 := by
  have hm : 0 < min D.R D.smoothRadius := lt_min D.radius_pos D.smoothRadius_pos
  have h1 := attachingModelPoint_norm_sq k3 (Real.sqrt (2*δ)) y u
  rw [Real.sq_sqrt (by positivity)] at h1
  have hH : handleHeight D = (min D.R D.smoothRadius)^2/16 := rfl
  have hR : cutRadius D = 9/8 * (min D.R D.smoothRadius / 4) := rfl
  rw [hH] at hδE
  rw [hR] at hy
  have hy0 := norm_nonneg y
  have hy2 : ‖y‖^2 < (9/8 * (min D.R D.smoothRadius / 4))^2 := by
    have : (0:ℝ) ≤ 9/8 * (min D.R D.smoothRadius / 4) := by positivity
    nlinarith
  have hsq : morseNorm 5 (attachingModelPoint k3 (Real.sqrt (2*δ)) y u)^2 < (min D.R D.smoothRadius / 2)^2 := by
    rw [h1]; nlinarith
  have hn0 : 0 ≤ morseNorm 5 (attachingModelPoint k3 (Real.sqrt (2*δ)) y u) :=
    norm_nonneg _
  by_contra hc
  push Not at hc
  nlinarith

theorem cut_inside_R (hδ : 0 < δ) (hδE : δ < handleHeight D / 2) (y : E2) (hy : ‖y‖ < cutRadius D)
    (u : CellBoundary 3) : morseNorm 5 (attachingModelPoint k3 (Real.sqrt (2*δ)) y u) ≤ D.R :=
  (cut_inside D hδ hδE y hy u).le.trans
    ((half_le_self (lt_min D.radius_pos D.smoothRadius_pos).le).trans (min_le_left _ _))

theorem cut_mem_source (hδ : 0 < δ) (hδE : δ < handleHeight D / 2) (w : NormalSphereProduct (cutRadius D)) :
    attachingModelPoint k3 (Real.sqrt (2*δ)) w.1.val w.2 ∈ D.χ.source :=
  D.closedBall_subset_source _ (cut_inside_R D hδ hδE w.1.val w.1.property w.2)

/-- The cut-level tube map: the literal ORIGINAL chart point. -/
def cutTubeMap (hδ : 0 < δ) (hδE : δ < handleHeight D / 2) (w : NormalSphereProduct (cutRadius D)) :
    CutLevel (f := f) (c := c) δ :=
  ⟨D.χ (attachingModelPoint k3 (Real.sqrt (2*δ)) w.1.val w.2), by
    rw [D.normalForm_on _ (cut_inside_R D hδ hδE w.1.val w.1.property w.2), attachingModelPoint_value,
      Real.sq_sqrt (by positivity)]
    ring⟩

/-- The independently specified ORIGINAL inverse-chart region in the cut level. -/
def cutTubeSet (δ : ℝ) : Set (CutLevel (f := f) (c := c) δ) :=
  {z | z.val ∈ D.χ.target ∧ morseNorm 5 (D.χ.symm z.val) < min D.R D.smoothRadius / 2 ∧
    ‖posPart k3 (D.χ.symm z.val)‖ < cutRadius D}

theorem cutTubeMap_mem (hδ : 0 < δ) (hδE : δ < handleHeight D / 2) (w : NormalSphereProduct (cutRadius D)) :
    cutTubeMap D hδ hδE w ∈ cutTubeSet D δ := by
  have hs := cut_mem_source D hδ hδE w
  refine ⟨D.χ.map_source hs, ?_, ?_⟩
  · simpa only [cutTubeMap, D.χ.left_inv hs] using cut_inside D hδ hδE w.1.val w.1.property w.2
  · simpa only [cutTubeMap, D.χ.left_inv hs, attachingModelPoint_positive] using w.1.property

theorem cutTubeSet_balance (z : cutTubeSet D δ) :
    ‖negPart k3 (D.χ.symm z.val.val)‖^2 = 2*δ + ‖posPart k3 (D.χ.symm z.val.val)‖^2 := by
  have hR : morseNorm 5 (D.χ.symm z.val.val) ≤ D.R :=
    z.property.2.1.le.trans
      ((half_le_self (lt_min D.radius_pos D.smoothRadius_pos).le).trans (min_le_left _ _))
  have hf := D.normalForm_on (D.χ.symm z.val.val) hR
  rw [D.χ.right_inv z.property.1, morseNormalForm_split] at hf
  have hz := z.val.property
  linarith

theorem cutTubeSet_direction_norm (hδ : 0 < δ) (z : cutTubeSet D δ) :
    ‖(attachingModelCoordinates k3 (Real.sqrt (2*δ)) (D.χ.symm z.val.val)).2‖ = 1 := by
  have hpos : 0 < Real.sqrt ((Real.sqrt (2*δ))^2 + ‖posPart k3 (D.χ.symm z.val.val)‖^2) := by
    have : 0 < Real.sqrt (2*δ) := Real.sqrt_pos.2 (by positivity)
    positivity
  have heq : Real.sqrt ((Real.sqrt (2*δ))^2 + ‖posPart k3 (D.χ.symm z.val.val)‖^2) =
      ‖negPart k3 (D.χ.symm z.val.val)‖ := by
    rw [Real.sq_sqrt (by positivity), ← cutTubeSet_balance D z, Real.sqrt_sq (norm_nonneg _)]
  change ‖(Real.sqrt ((Real.sqrt (2*δ))^2 + ‖posPart k3 (D.χ.symm z.val.val)‖^2))⁻¹ •
    negPart k3 (D.χ.symm z.val.val)‖ = 1
  rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_nonneg (Real.sqrt_nonneg _), ← heq,
    inv_mul_cancel₀ hpos.ne']

/-- The exact ORIGINAL inverse coordinates. -/
def cutTubeInverse (hδ : 0 < δ) (z : cutTubeSet D δ) : NormalSphereProduct (cutRadius D) :=
  (⟨(attachingModelCoordinates k3 (Real.sqrt (2*δ)) (D.χ.symm z.val.val)).1, z.property.2.2⟩,
   ⟨(attachingModelCoordinates k3 (Real.sqrt (2*δ)) (D.χ.symm z.val.val)).2, cutTubeSet_direction_norm D hδ z⟩)

def cutTubeMapToSet (hδ : 0 < δ) (hδE : δ < handleHeight D / 2) (w : NormalSphereProduct (cutRadius D)) :
    cutTubeSet D δ := ⟨cutTubeMap D hδ hδE w, cutTubeMap_mem D hδ hδE w⟩

theorem cutTube_left_inv (hδ : 0 < δ) (hδE : δ < handleHeight D / 2) (w : NormalSphereProduct (cutRadius D)) :
    cutTubeInverse D hδ (cutTubeMapToSet D hδ hδE w) = w := by
  have hs := cut_mem_source D hδ hδE w
  have hcoords := attachingModelCoordinates_point k3 (Real.sqrt_pos.2 (by positivity : (0:ℝ) < 2*δ))
    w.1.val w.2
  apply Prod.ext
  · apply Subtype.ext
    change (attachingModelCoordinates k3 (Real.sqrt (2*δ))
      (D.χ.symm (D.χ (attachingModelPoint k3 (Real.sqrt (2*δ)) w.1.val w.2)))).1 = w.1.val
    rw [D.χ.left_inv hs]
    exact congrArg Prod.fst hcoords
  · apply Subtype.ext
    change (attachingModelCoordinates k3 (Real.sqrt (2*δ))
      (D.χ.symm (D.χ (attachingModelPoint k3 (Real.sqrt (2*δ)) w.1.val w.2)))).2 = w.2.val
    rw [D.χ.left_inv hs]
    exact congrArg Prod.snd hcoords

theorem cutTube_right_inv (hδ : 0 < δ) (hδE : δ < handleHeight D / 2) (z : cutTubeSet D δ) :
    cutTubeMapToSet D hδ hδE (cutTubeInverse D hδ z) = z := by
  apply Subtype.ext
  apply Subtype.ext
  change D.χ (recombine k3
    ((Real.sqrt ((Real.sqrt (2*δ))^2 + ‖posPart k3 (D.χ.symm z.val.val)‖^2)) •
      ((Real.sqrt ((Real.sqrt (2*δ))^2 + ‖posPart k3 (D.χ.symm z.val.val)‖^2))⁻¹ •
        negPart k3 (D.χ.symm z.val.val))) (posPart k3 (D.χ.symm z.val.val))) = z.val.val
  have hpos : 0 < Real.sqrt ((Real.sqrt (2*δ))^2 + ‖posPart k3 (D.χ.symm z.val.val)‖^2) := by
    have : 0 < Real.sqrt (2*δ) := Real.sqrt_pos.2 (by positivity)
    positivity
  rw [smul_smul, mul_inv_cancel₀ hpos.ne', one_smul, recombine_decompose, D.χ.right_inv z.property.1]

theorem continuous_cutTubeMapToSet (hδ : 0 < δ) (hδE : δ < handleHeight D / 2) :
    Continuous (cutTubeMapToSet D hδ hδE) := by
  have hleft : Continuous (fun w : NormalSphereProduct (cutRadius D) => w.1.val) :=
    continuous_subtype_val.comp (continuous_fst : Continuous (fun w : NormalSphereProduct (cutRadius D) => w.1))
  have hpre : Continuous (fun w : NormalSphereProduct (cutRadius D) => ((w.1.val : E2), w.2)) :=
    hleft.prodMk continuous_snd
  have hmodel : Continuous (fun p : E2 × CellBoundary 3 => attachingModelPoint k3 (Real.sqrt (2*δ)) p.1 p.2) :=
    continuous_attachingModelPoint k3 (Real.sqrt (2*δ))
  have hm : Continuous (fun w : NormalSphereProduct (cutRadius D) =>
      attachingModelPoint k3 (Real.sqrt (2*δ)) w.1.val w.2) := by
    simpa only [Function.comp_def] using hmodel.comp hpre
  have hactual : Continuous (fun w : NormalSphereProduct (cutRadius D) =>
      D.χ (attachingModelPoint k3 (Real.sqrt (2*δ)) w.1.val w.2)) := by
    apply continuousOn_univ.mp
    exact D.χ.continuousOn_toFun.comp hm.continuousOn (fun w _ => cut_mem_source D hδ hδE w)
  exact (hactual.subtype_mk _).subtype_mk _

theorem continuous_cutTubeInverse (hδ : 0 < δ) : Continuous (cutTubeInverse D hδ) := by
  have hval : Continuous (fun z : cutTubeSet D δ => z.val.val) :=
    continuous_subtype_val.comp continuous_subtype_val
  have hchi : Continuous (fun z : cutTubeSet D δ => D.χ.symm z.val.val) := by
    apply continuousOn_univ.mp
    exact D.χ.symm.continuousOn_toFun.comp hval.continuousOn (fun z _ => z.property.1)
  have hc := (continuous_attachingModelCoordinates k3 (Real.sqrt_pos.2 (by positivity : (0:ℝ) < 2*δ))).comp hchi
  exact ((continuous_fst.comp hc).subtype_mk _).prodMk ((continuous_snd.comp hc).subtype_mk _)

/-- The actual cut-level product homeomorphism. -/
def cutTubeHomeomorph (hδ : 0 < δ) (hδE : δ < handleHeight D / 2) :
    NormalSphereProduct (cutRadius D) ≃ₜ cutTubeSet D δ where
  toFun := cutTubeMapToSet D hδ hδE
  invFun := cutTubeInverse D hδ
  left_inv := cutTube_left_inv D hδ hδE
  right_inv := cutTube_right_inv D hδ hδE
  continuous_toFun := continuous_cutTubeMapToSet D hδ hδE
  continuous_invFun := continuous_cutTubeInverse D hδ

theorem isOpen_cutTubeSet (δ : ℝ) : IsOpen (cutTubeSet D δ) := by
  have hO : IsOpen {z : CutLevel (f := f) (c := c) δ | z.val ∈ D.χ.target} :=
    D.χ.open_target.preimage continuous_subtype_val
  have hchi : ContinuousOn (fun z : CutLevel (f := f) (c := c) δ => D.χ.symm z.val)
      {z | z.val ∈ D.χ.target} :=
    D.χ.symm.continuousOn_toFun.comp continuous_subtype_val.continuousOn (fun _ hz => hz)
  have hnorm : Continuous (morseNorm 5) := continuous_norm.comp (PiLp.continuous_toLp 2 _)
  have hmodel : IsOpen {y : MorseModel 5 | morseNorm 5 y < min D.R D.smoothRadius / 2 ∧
      ‖posPart k3 y‖ < cutRadius D} :=
    (isOpen_lt hnorm continuous_const).inter (isOpen_lt (continuous_posPart k3).norm continuous_const)
  exact hchi.isOpen_inter_preimage hO hmodel

end Model

/-! ## Native smoothness and the level diffeomorphism -/

section Native
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} (hg : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ g) {c : ℝ}
variable (D : MorseChart 5 3 k3 c fiveModel g) {δ : ℝ} (hδ : 0 < δ) (hδE : δ < handleHeight D / 2)

omit [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] in
include hδ hδE in
theorem cutTube_ambient_contMDiff :
    ContMDiff NormalProductModel fiveModel ∞
      (fun w : NormalSphereProduct (cutRadius D) => (cutTubeMap D hδ hδE w).val) := by
  intro w
  have hinput := (normalSphereProduct_val_smooth (cutRadius D)).contMDiffAt (x := w)
  have hb : attachingModelPoint k3 (Real.sqrt (2*δ)) w.1.val w.2 ∈ ball (0:MorseModel 5) D.smoothRadius := by
    rw [mem_ball, dist_zero_right]
    exact (supNorm_le_morseNorm _).trans_lt ((cut_inside D hδ hδE w.1.val w.1.property w.2).trans_le
      ((half_le_self (lt_min D.radius_pos D.smoothRadius_pos).le).trans (min_le_right _ _)))
  have hamb : ContMDiffAt 𝓘(ℝ, E2 × E3) fiveModel ∞
      (fun p : E2 × E3 => D.χ (recombine k3 ((Real.sqrt ((Real.sqrt (2*δ))^2 + ‖p.1‖^2)) • p.2) p.1))
      (w.1.val, w.2.val) :=
    (D.contMDiffOn.contMDiffAt (isOpen_ball.mem_nhds hb)).comp (w.1.val, w.2.val)
      (ActualMorseLevelSpheres.contDiff_attachingAmbientModel k3
        (Real.sqrt_pos.2 (by positivity : (0:ℝ) < 2*δ))).contMDiff.contMDiffAt
  have h := hamb.comp w hinput
  simpa only [Function.comp_def, cutTubeMap, attachingModelPoint] using h

omit [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] in
include hδ hδE in
theorem cutTube_native_ambient_smooth :
    ContMDiff NormalProductModel nativeModel ∞
      (fun w : NormalSphereProduct (cutRadius D) => (cutTubeMap D hδ hδE w).val) :=
  (fiveCoordinates.contMDiff_transContinuousLinearEquiv_right (I := nativeModel)).mp
    (cutTube_ambient_contMDiff D hδ hδE)

variable {lo hi : ℝ} (R : RegularBand U g lo hi) (hτ : c - δ ∈ Icc lo hi)

/-- The cut-level tube region, as an open subset of the actual level. -/
def cutTubeOpen : Opens (FullLevel U g (c - δ)) := ⟨cutTubeSet D δ, isOpen_cutTubeSet D δ⟩

include hδ hδE in
theorem cutTube_level_smooth :
    letI := bandLevelChartedSpace R hg (c - δ) hτ
    ContMDiff NormalProductModel (𝓡∂ 4) ∞
      (fun w : NormalSphereProduct (cutRadius D) => (cutTubeMap D hδ hδE w : FullLevel U g (c - δ))) := by
  let _ := bandLevelChartedSpace R hg (c - δ) hτ
  exact (actualFullLevel_contMDiff_iff U g hg (c - δ) (bandInteriorRegular R _ hτ) (bandBottomRegular R _ hτ)
    (bandTopRegular R _ hτ) le_rfl).mpr (cutTube_native_ambient_smooth D hδ hδE)

omit hδ in
theorem cutTube_inverseChart_smooth :
    letI := bandLevelChartedSpace R hg (c - δ) hτ
    ContMDiff (𝓡∂ 4) 𝓘(ℝ, MorseModel 5) ∞ (fun z : cutTubeOpen D (δ := δ) => D.χ.symm z.val.val) := by
  let _ := bandLevelChartedSpace R hg (c - δ) hτ
  have hincl := actualFullLevel_native_inclusion_smooth U g hg (c - δ) (bandInteriorRegular R _ hτ)
    (bandBottomRegular R _ hτ) (bandTopRegular R _ hτ)
  have hval : ContMDiff (𝓡∂ 4) nativeModel ∞ (fun z : cutTubeOpen D (δ := δ) => z.val.val) :=
    hincl.comp (contMDiff_subtype_val (I := 𝓡∂ 4) (U := cutTubeOpen D (δ := δ)))
  have hsymm : ContMDiffOn nativeModel 𝓘(ℝ, MorseModel 5) ∞ D.χ.symm
      (D.χ '' ball (0:MorseModel 5) D.smoothRadius) :=
    (fiveCoordinates.contMDiffOn_transContinuousLinearEquiv_left (I := nativeModel)).mp D.symm_contMDiffOn
  have hmaps (z : cutTubeOpen D (δ := δ)) : z.val.val ∈ D.χ '' ball (0:MorseModel 5) D.smoothRadius := by
    refine ⟨D.χ.symm z.val.val, ?_, D.χ.right_inv z.property.1⟩
    rw [mem_ball, dist_zero_right]
    apply (supNorm_le_morseNorm _).trans_lt
    exact z.property.2.1.trans_le
      ((half_le_self (lt_min D.radius_pos D.smoothRadius_pos).le).trans (min_le_right _ _))
  exact contMDiffOn_univ.mp (hsymm.comp hval.contMDiffOn (fun z _ => hmaps z))

include hδ in
theorem cutTube_inverse_smooth :
    letI := bandLevelChartedSpace R hg (c - δ) hτ
    ContMDiff (𝓡∂ 4) NormalProductModel ∞ (fun z : cutTubeOpen D (δ := δ) => cutTubeInverse D hδ z) := by
  let _ := bandLevelChartedSpace R hg (c - δ) hτ
  let _ : IsManifold (𝓡∂ 4) ∞ (FullLevel U g (c - δ)) :=
    actualFullLevel_isManifold U g hg (c - δ) (bandInteriorRegular R _ hτ) (bandBottomRegular R _ hτ)
      (bandTopRegular R _ hτ)
  have hchi := cutTube_inverseChart_smooth hg D R hτ
  have hcoords := (contDiff_attachingModelCoordinates
    (Real.sqrt_pos.2 (by positivity : (0:ℝ) < 2*δ))).contMDiff.comp hchi
  have hfirst : ContMDiff (𝓡∂ 4) 𝓘(ℝ,E2) ∞ (fun z : cutTubeOpen D (δ := δ) =>
      (attachingModelCoordinates k3 (Real.sqrt (2*δ)) (D.χ.symm z.val.val)).1) :=
    (ContinuousLinearMap.fst ℝ E2 E3).contMDiff.comp hcoords
  have hsecond : ContMDiff (𝓡∂ 4) 𝓘(ℝ,E3) ∞ (fun z : cutTubeOpen D (δ := δ) =>
      (attachingModelCoordinates k3 (Real.sqrt (2*δ)) (D.χ.symm z.val.val)).2) :=
    (ContinuousLinearMap.snd ℝ E2 E3).contMDiff.comp hcoords
  have hb := normalBall_factor_smooth (cutRadius D) _ hfirst (fun z => z.property.2.2)
  have hs := cellBoundary3_factor_smooth _ hsecond (fun z => cutTubeSet_direction_norm D hδ z)
  exact hb.prodMk hs

/-- **The actual cut-level tube diffeomorphism.** -/
def cutTubeDiffeomorph :
    letI := bandLevelChartedSpace R hg (c - δ) hτ
    NormalSphereProduct (cutRadius D) ≃ₘ⟮NormalProductModel, 𝓡∂ 4⟯ cutTubeOpen D (δ := δ) := by
  letI := bandLevelChartedSpace R hg (c - δ) hτ
  refine { toEquiv := (cutTubeHomeomorph D hδ hδE).toEquiv
           contMDiff_toFun := ?_
           contMDiff_invFun := by
             change ContMDiff (𝓡∂ 4) NormalProductModel ∞ (fun z : cutTubeOpen D (δ := δ) => cutTubeInverse D hδ z)
             exact cutTube_inverse_smooth hg D hδ R hτ }
  exact (ContMDiff.subtypeVal_comp_iff (cutTubeOpen D (δ := δ))
    (fun w : NormalSphereProduct (cutRadius D) => cutTubeMapToSet D hδ hδE w)).mp
      (cutTube_level_smooth hg D hδ hδE R hτ)

end Native

/-! ## N4a producer and raw N3 consumer -/

section Producer
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {f₀ : P→ℝ} {f₁ : U→ℝ} {u v : ℝ}
  {N : Set (CappedCylinder (U:Set P))}

/-- **N4a PROVED (generic producer).** -/
theorem cutLevelTubeTarget_holds (hg : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ g) :
    cutLevelTubeTarget (U := U) hg := by
  intro c D δ hδ hδE hint lo hi R B hτ s hs
  let _ := bandLevelChartedSpace R hg (c - δ) hτ
  let _ := bandLevelChartedSpace R hg s hs
  refine ⟨cutRadius_gt D, cutTubeOpen D, cutTubeDiffeomorph hg D hδ hδE R hτ,
    transportedTubeOpen (B.maps (c - δ) hτ s hs) (cutTubeOpen D),
    transportedTubeDiffeomorph (B.maps (c - δ) hτ s hs) (cutTubeOpen D) (cutTubeDiffeomorph hg D hδ hδE R hτ),
    fun _ => rfl, ?_, fun _ => Iff.rfl, ?_, fun _ => rfl, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    refine ⟨rfl, ?_⟩
    show (Real.sqrt ((Real.sqrt (2*δ))^2 + _))⁻¹ • _ = _
    rw [Real.sq_sqrt (by positivity)]
  · intro y
    constructor
    · rintro ⟨x, hx, hxy⟩
      rw [← hxy, Diffeomorph.symm_apply_apply]
      exact hx
    · intro h
      exact ⟨_, h, Diffeomorph.apply_symm_apply _ _⟩
  · intro z
    exact B.apply_flow _ hτ _ hs _
  · intro y x hx
    rw [transportedTubeDiffeomorph_symm_apply]
    congr 1
    exact Subtype.ext hx.symm
  · intro h0
    have hcm : ContMDiff 𝓘(ℝ,E2) NormalProductModel ∞
        (fun m : CellBoundary 3 => ((⟨0, h0⟩ : NormalBall (9/8 * handleRadius D)), m)) :=
      contMDiff_const.prodMk contMDiff_id
    have hsm := (contMDiff_subtype_val (I := 𝓡∂ 4)
      (U := transportedTubeOpen (B.maps (c - δ) hτ s hs) (cutTubeOpen D))).comp
      ((transportedTubeDiffeomorph (B.maps (c - δ) hτ s hs) (cutTubeOpen D)
        (cutTubeDiffeomorph hg D hδ hδE R hτ)).contMDiff.comp hcm)
    refine ⟨hsm, Continuous.isClosedEmbedding hsm.continuous ?_⟩
    intro m m' hmm
    have h1 := (transportedTubeDiffeomorph (B.maps (c - δ) hτ s hs) (cutTubeOpen D)
      (cutTubeDiffeomorph hg D hδ hδE R hτ)).injective (Subtype.ext hmm)
    exact congrArg Prod.snd h1
  · intro z
    have hI := hint _ (cut_mem_source D hδ hδE z)
    refine ⟨hI, ?_, ?_⟩
    · rintro ⟨x, hx⟩
      have hb := ActualGlobalBoundaryRegularity.bottom_isBoundaryPoint (U := U) x
      rw [hx] at hb
      exact (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint _).1 hI hb
    · rintro ⟨x, hx⟩
      have hb := ActualGlobalBoundaryRegularity.top_isBoundaryPoint (U := U) x
      rw [hx] at hb
      exact (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint _).1 hI hb
  · intro z
    show ((B.maps (c - δ) hτ s hs (cutTubeDiffeomorph hg D hδ hδE R hτ z).val).val ∈ _ ↔ _) ∧
      ((B.maps (c - δ) hτ s hs (cutTubeDiffeomorph hg D hδ hδE R hτ z).val).val ∈ _ ↔ _)
    rw [B.apply_flow]
    exact B.dynamics.ends _ _

/-- **N4a PROVED (raw consumer on the actual N3 data).** -/
theorem cutTubeRawTarget_holds :
    cutTubeRawTarget (U := U) (g := g) (f₀ := f₀) (f₁ := f₁) (u := u) (v := v) (N := N) := by
  intro A₀ F hends c₂ hc₂ c₃ hc₃ G p₂ hk2 hdome p₃ hk3 η₂ hη₂ η₃ hη₃
  obtain ⟨C₂, _, C₃, _, _, _, _, _, _, H₂, lo₃, hi₃, R₃, B₃, ε₃, L, _, _, Θ₃, _, _, hsl, _, _, _, _, _, _, _,
    _, hε₃, hlo₃, hshi₃, _, _, _, _, _, _, _, _, _, _, _, _, hΘ3f, _, hmark2, _⟩ :=
    twoCriticalMarkedCompositionTarget_holds A₀ F hends c₂ hc₂ c₃ hc₃ G p₂ hk2 hdome p₃ hk3 η₂ hη₂ η₃ hη₃
  have hδ₃ := C₃.scales.cut_eq
  have hsl' : c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2 < c₃ - C₃.scales.cut.δ := by
    rw [hδ₃]; exact hsl
  have hτ : c₃ - C₃.scales.cut.δ ∈ Icc lo₃ hi₃ := ⟨by linarith, hshi₃.le⟩
  have hs : c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2 ∈ Icc lo₃ hi₃ := ⟨by linarith, by linarith⟩
  have hχ := toIndexThree_χ (F.interior.D p₃.val) hk3 p₃.property
  have hRad := toIndexThree_handleRadius (F.interior.D p₃.val) hk3 p₃.property
  have hHt := toIndexThree_handleHeight (F.interior.D p₃.val) hk3 p₃.property
  have hR0 := beltNormalRadius_pos (F.interior.D p₃.val)
  have hsle := (C₃.scales.cut.d (.inl p₃)).s_le
  have hspos := (C₃.scales.cut.d (.inl p₃)).s_pos
  have hκ : handleRadius (F.interior.D p₃.val) * (C₃.scales.cut.d (.inl p₃)).s <
      9/8 * handleRadius (indexThreeChart F p₃ hk3) := by
    show _ < 9/8 * handleRadius (toIndexThree (F.interior.D p₃.val) hk3 p₃.property)
    rw [hRad]; nlinarith
  have hδpos : 0 < C₃.scales.cut.δ := C₃.scales.cut.δ_pos
  have hδE : C₃.scales.cut.δ < handleHeight (indexThreeChart F p₃ hk3) / 2 := by
    have h1 := (C₃.scales.cut.d (.inl p₃)).δ_small
    rw [C₃.scales.cut.δ_eq (.inl p₃), C₃.scales.cut.E_eq (.inl p₃)] at h1
    show _ < handleHeight (toIndexThree (F.interior.D p₃.val) hk3 p₃.property) / 2
    rw [hHt]; exact h1
  have hint : ∀ y ∈ (indexThreeChart F p₃ hk3).χ.source,
      nativeModel.IsInteriorPoint ((indexThreeChart F p₃ hk3).χ y) := by
    intro y hy
    have hy' : y ∈ (F.interior.D p₃.val).χ.source := by
      have : (indexThreeChart F p₃ hk3).χ = (F.interior.D p₃.val).χ := hχ
      rw [this] at hy; exact hy
    have : (indexThreeChart F p₃ hk3).χ y = (F.interior.D p₃.val).χ y := by
      show (toIndexThree (F.interior.D p₃.val) hk3 p₃.property).χ y = _
      rw [hχ]
    rw [this]
    exact F.interior.interior p₃.val _ ((F.interior.D p₃.val).χ.map_source hy')
  obtain ⟨-, Oτ, Tτ, Os, Ts, hTf, -, -, -, hTsmap, hTsflow, hTsinv, -, -, -⟩ :=
    cutLevelTubeTarget_holds A₀.smooth (indexThreeChart F p₃ hk3) C₃.scales.cut.δ hδpos hδE hint R₃ B₃ hτ _ hs
  refine ⟨C₂, C₃, H₂, lo₃, hi₃, R₃, B₃, L, Θ₃, hτ, hs, hΘ3f, hχ, hRad, hκ, ?_⟩
  refine ⟨Oτ, Tτ, Os, Ts, ?_, hTsmap, hTsinv, ?_⟩
  · intro z
    rw [hTf z]
    show (toIndexThree (F.interior.D p₃.val) hk3 p₃.property).χ _ = _
    rw [hχ]
  · intro w₃ hn h
    obtain ⟨hpt, -, hrest⟩ := hmark2 (Θ₃.symm w₃)
    rw [Homeomorph.apply_symm_apply] at hpt
    obtain ⟨hglue, hH, -, -⟩ := hrest h
    refine ⟨?_, hglue⟩
    rw [hH, hTsflow, hpt]
    show _ = B₃.dynamics.flow ((toIndexThree (F.interior.D p₃.val) hk3 p₃.property).χ _) _
    rw [hχ]
    congr 2
    simp only [attachingModelPoint]
    rw [Real.sq_sqrt (by positivity), hδ₃, show 2 * (C₃.scales.b / 4) = C₃.scales.b / 2 by ring, add_comm]
end Producer

end Poincare4D.ActualMeridianLocalNormalForm

#print axioms Poincare4D.ActualMeridianLocalNormalForm.cutLevelTubeTarget_holds
#print axioms Poincare4D.ActualMeridianLocalNormalForm.cutTubeRawTarget_holds
