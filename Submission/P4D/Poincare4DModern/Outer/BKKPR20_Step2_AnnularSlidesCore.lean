import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.AnnularFramedSphere4D
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step3_CliffordTubingAndSardDuals5D
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step12_HandleTradingSurgery5D
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step12_Morse23HandlebodyToRegular5D
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step12_HandleTradingAndSlides5D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16GlobalProp16Unconditional4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Pillar 2B Step 2 (Core) — Annular Smooth Framed 2-Sphere Intersection Calculus,
`S²` Orientation-Preserving Reparametrizations, and Annular Smooth Framed Neck Gluing

Provides the complete annular framed 2-sphere calculus (with **ZERO** nullhomotopy assumption on `M`,
valid for non-nullhomotopic belt and attaching 2-spheres in `S² × S²` and middle levels `M_{5/2}`):

1. `annularSphereAlgInter`, exact symmetry (`annularSphereAlgInter_comm`), proof irrelevance,
   and compatibility with `CInfFramedSphere.toAnnular`.
2. Framed sphere operations:
   - `AnnularCInfFramedSphere.reverseOrientStep2` + exact negation `annularSphereAlgInter_reverseOrient_rightStep2`,
   - `AnnularCInfFramedSphere.shiftFrameStep2` (normal translation & tube shrinking) + `IsRegular`
     persistence for small pushoffs,
   - `AnnularCInfFramedSphere.flipNormalFrame` (negates 4D framing Jacobian determinant while keeping
     `core` and `annularSphereAlgInter` identically unchanged),
   - `AnnularCInfFramedSphere.rotNormalFrame` (`SO(2)` rotation of the normal fiber),
   - `OrientationPreservingS2Diffeo` + `AnnularCInfFramedSphere.reparamS2Step2`, with explicit closed-form
     `rotZS2`, `rotYS2`, `mobiusZS2`, `mobiusShiftS2`, and `exists_so3_map_to_southPole` /
     `exists_so3_map_to_northPole`.
3. `AnnularSmoothFramedNeckData` + `toAnnularCInfFramedSphere` (extending from `S² × {‖v‖² ≤ 2}` to
   `annularSphereDomain` via `annularRadialPullback`), proving exact additivity
   `annularSphereAlgInter_smoothFramedNeck_right`, subtraction
   `annularSphereAlgInter_smoothFramedNeck_neg_right`, and `IsRegular` preservation.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Outer

open Set Metric Topology Filter Function
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped NNReal Topology ContDiff Manifold BigOperators

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

/-! ## Part 1 — `annularSphereAlgInter` & Elementary Symmetry / Orientation Reversal -/

section AnnularAlgInter

/-- **Genuine Annular `C^∞` Framed-Sphere Algebraic Intersection Number (`annularSphereAlgInter`)**:
Exact sum of `manifoldTransverseSign4D orient` over all finite coincidence points `(x, y) ∈ S² × S²`
with `S.core x = T.core y`. Imposes **ZERO** nullhomotopy assumption on `S` or `T`! -/
def annularSphereAlgInter (orient : SmoothOrientation4D M) {K₁ K₂ : Set M}
    (S : AnnularCInfFramedSphere M K₁) (T : AnnularCInfFramedSphere M K₂)
    (hfin : {p : SphereS2 × SphereS2 | S.core p.1 = T.core p.2}.Finite) : ℤ :=
  @Finset.sum _ _ _ (@Finset.univ _ hfin.fintype)
    fun p : ↥{p : SphereS2 × SphereS2 | S.core p.1 = T.core p.2} =>
      manifoldTransverseSign4D orient (annularLocalCoreMap4D S p.1.1) (annularLocalCoreMap4D T p.1.2)
        (sphereLocalCoord4D p.1.1) (sphereLocalCoord4D p.1.2)

lemma annularSphereAlgInter_proof_irrel (orient : SmoothOrientation4D M) {K₁ K₂ : Set M}
    (S : AnnularCInfFramedSphere M K₁) (T : AnnularCInfFramedSphere M K₂)
    (hfin₁ hfin₂ : {p : SphereS2 × SphereS2 | S.core p.1 = T.core p.2}.Finite) :
    annularSphereAlgInter orient S T hfin₁ = annularSphereAlgInter orient S T hfin₂ := rfl

lemma annularSphereAlgInter_eq_zero_of_disjoint (orient : SmoothOrientation4D M) {K₁ K₂ : Set M}
    (S : AnnularCInfFramedSphere M K₁) (T : AnnularCInfFramedSphere M K₂)
    (hdisj : Disjoint (Set.range S.core) (Set.range T.core))
    (hfin : {p : SphereS2 × SphereS2 | S.core p.1 = T.core p.2}.Finite) :
    annularSphereAlgInter orient S T hfin = 0 := by
  unfold annularSphereAlgInter
  apply Finset.sum_eq_zero
  intro p _
  exact False.elim (Set.disjoint_left.mp hdisj ⟨p.1.1, rfl⟩ ⟨p.1.2, p.2.symm⟩)

lemma annularSphereAlgInter_toAnnular_eq (orient : SmoothOrientation4D M) {K₁ K₂ : Set M}
    (S : CInfFramedSphere M K₁) (T : CInfFramedSphere M K₂)
    (hfin : {p : SphereS2 × SphereS2 | S.core p.1 = T.core p.2}.Finite) :
    annularSphereAlgInter orient S.toAnnular T.toAnnular hfin =
      cinfSphereAlgInter orient S T hfin := rfl

/-- **Exact Symmetry of `annularSphereAlgInter` in 4D (`S · T = T · S`)**. -/
theorem annularSphereAlgInter_comm (orient : SmoothOrientation4D M) {K₁ K₂ : Set M}
    (S : AnnularCInfFramedSphere M K₁) (T : AnnularCInfFramedSphere M K₂)
    (hfin : {p : SphereS2 × SphereS2 | S.core p.1 = T.core p.2}.Finite) :
    ∃ hfinS : {p : SphereS2 × SphereS2 | T.core p.1 = S.core p.2}.Finite,
      annularSphereAlgInter orient T S hfinS = annularSphereAlgInter orient S T hfin := by
  let eSwap : ↥{p : SphereS2 × SphereS2 | T.core p.1 = S.core p.2} ≃
      ↥{p : SphereS2 × SphereS2 | S.core p.1 = T.core p.2} :=
    { toFun := fun p => ⟨(p.1.2, p.1.1), p.2.symm⟩
      invFun := fun q => ⟨(q.1.2, q.1.1), q.2.symm⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have := hfin.to_subtype
  have hfinS : {p : SphereS2 × SphereS2 | T.core p.1 = S.core p.2}.Finite :=
    Set.finite_coe_iff.mp (Finite.of_equiv _ eSwap.symm)
  refine ⟨hfinS, ?_⟩
  unfold annularSphereAlgInter
  have hcomp := @Equiv.sum_comp _ _ ℤ hfinS.fintype hfin.fintype inferInstance eSwap
    (fun q : ↥{p : SphereS2 × SphereS2 | S.core p.1 = T.core p.2} =>
      manifoldTransverseSign4D orient (annularLocalCoreMap4D S q.1.1) (annularLocalCoreMap4D T q.1.2)
        (sphereLocalCoord4D q.1.1) (sphereLocalCoord4D q.1.2))
  rw [← hcomp]
  apply Finset.sum_congr rfl
  intro p _
  have hEq : annularLocalCoreMap4D S p.1.2 (sphereLocalCoord4D p.1.2) =
      annularLocalCoreMap4D T p.1.1 (sphereLocalCoord4D p.1.1) := by
    rw [annularLocalCoreMap4D_apply_coord, annularLocalCoreMap4D_apply_coord]
    exact p.2.symm
  exact manifoldTransverseSign4D_swap orient hEq

/-- Regularity predicate: bijective framing 4×4 Jacobian at every `θ : SphereS2`. -/
def AnnularCInfFramedSphere.IsRegular {K : Set M} (g : AnnularCInfFramedSphere M K) : Prop :=
  ∀ θ : SphereS2, Function.Bijective
    (fderiv ℝ (chartAt Euc4 (g.core θ) ∘ annularLocalFramedMap4D g θ)
      (euc2ProdToEuc4 (sphereLocalCoord4D θ, (0 : Euc 2))))

/-- Linear equivalence `Euc4 ≃L[ℝ] Euc 2 × Euc 2`. -/
def euc4ProdCLEStep2 : Euc4 ≃L[ℝ] (Euc 2 × Euc 2) :=
  ({ toFun := euc4ToEuc2Prod
     invFun := euc2ProdToEuc4
     left_inv := euc2ProdToEuc4_euc4ToEuc2Prod
     right_inv := euc4ToEuc2Prod_euc2ProdToEuc4
     map_add' := fun _ _ => Prod.ext (by ext i; fin_cases i <;> rfl) (by ext i; fin_cases i <;> rfl)
     map_smul' := fun _ _ => Prod.ext (by ext i; fin_cases i <;> rfl) (by ext i; fin_cases i <;> rfl) } :
    Euc4 ≃ₗ[ℝ] (Euc 2 × Euc 2)).toContinuousLinearEquiv

/-- Reflection `(u₀, u₁) ↦ (-u₀, u₁)` on `Euc 2` (`det = -1`). -/
def reflectX0Euc2CLEStep2 : Euc 2 ≃L[ℝ] Euc 2 :=
  ({ toFun := fun u => WithLp.toLp 2 ![-u 0, u 1]
     invFun := fun u => WithLp.toLp 2 ![-u 0, u 1]
     left_inv := fun u => by ext i; fin_cases i <;> simp
     right_inv := fun u => by ext i; fin_cases i <;> simp
     map_add' := fun a b => by ext i; fin_cases i <;> simp; ring
     map_smul' := fun c a => by ext i; fin_cases i <;> simp } :
    Euc 2 ≃ₗ[ℝ] Euc 2).toContinuousLinearEquiv

lemma reflectX0Euc2CLEStep2_norm (u : Euc 2) : ‖reflectX0Euc2CLEStep2 u‖ = ‖u‖ := by
  have hsq : ‖reflectX0Euc2CLEStep2 u‖ ^ 2 = ‖u‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
    simp [reflectX0Euc2CLEStep2]
  nlinarith [norm_nonneg (reflectX0Euc2CLEStep2 u), norm_nonneg u]

/-- Block linear map `(z₀, z₁, z₂, z₃) ↦ (z₀, z₁, -z₂, z₃)` on `Euc4` (`det = -1`). -/
def reflectX2Euc4CLEStep2 : Euc4 ≃L[ℝ] Euc4 :=
  ({ toFun := fun z => WithLp.toLp 2 ![z 0, z 1, -z 2, z 3]
     invFun := fun z => WithLp.toLp 2 ![z 0, z 1, -z 2, z 3]
     left_inv := fun z => by ext i; fin_cases i <;> simp
     right_inv := fun z => by ext i; fin_cases i <;> simp
     map_add' := fun a b => by ext i; fin_cases i <;> simp; ring
     map_smul' := fun c a => by ext i; fin_cases i <;> simp } :
    Euc4 ≃ₗ[ℝ] Euc4).toContinuousLinearEquiv

private lemma toMatrix_basisFun_apply_step2 {n : ℕ} (L : Euc n →ₗ[ℝ] Euc n) (i j : Fin n) :
    LinearMap.toMatrix (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin n) ℝ).toBasis L i j =
      L (EuclideanSpace.single j (1 : ℝ)) i := by
  rw [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis,
    OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr]
  have hkj : (EuclideanSpace.basisFun (Fin n) ℝ) j = EuclideanSpace.single j (1 : ℝ) := by
    ext k; simp [EuclideanSpace.basisFun_apply, EuclideanSpace.single]
  rw [hkj]

private lemma det_ne_zero_of_bijective_step2 {n : ℕ} {L : Euc n →ₗ[ℝ] Euc n}
    (hbij : Function.Bijective L) : LinearMap.det L ≠ 0 := by
  let e := LinearEquiv.ofBijective L hbij
  intro h0
  have h1 : LinearMap.det (e.symm.toLinearMap.comp L) = 1 := by
    have hcomp : e.symm.toLinearMap.comp L = LinearMap.id :=
      LinearMap.ext fun x => e.symm_apply_apply x
    rw [hcomp, LinearMap.det_id]
  rw [LinearMap.det_comp, h0, mul_zero] at h1
  norm_num at h1

private lemma bijective_of_det_ne_zero_step2 {n : ℕ} {L : Euc n →ₗ[ℝ] Euc n}
    (hdet : LinearMap.det L ≠ 0) : Function.Bijective L := by
  obtain ⟨u, hu⟩ := (LinearMap.isUnit_iff_isUnit_det L).mpr (isUnit_iff_ne_zero.mpr hdet)
  have h1 : (↑u⁻¹ : Module.End ℝ (Euc n)) * L = 1 := by rw [← hu]; exact u.inv_mul
  have hinj : Function.Injective L := fun a b hEq => by
    have h2 : ((↑u⁻¹ : Module.End ℝ (Euc n)) * L) a = ((↑u⁻¹ : Module.End ℝ (Euc n)) * L) b :=
      congrArg (↑u⁻¹ : Module.End ℝ (Euc n)) hEq
    simpa [h1] using h2
  exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩

private lemma proj_apply_step2 {n : ℕ} (j : Fin n) (v : Euc n) :
    (EuclideanSpace.proj (𝕜 := ℝ) j) v = v j := rfl

private lemma mem_sphereS2_iff_norm_eq_one {x : Euc 3} : x ∈ SphereS2 ↔ ‖x‖ = 1 :=
  mem_sphere_zero_iff_norm

private lemma one_add_mul_pos_of_abs_lt_one {a t : ℝ} (ha : |a| < 1) (ht : -1 ≤ t ∧ t ≤ 1) :
    0 < 1 + a * t := by
  have habs : |a * t| < 1 := by
    rw [abs_mul]
    have ht1 : |t| ≤ 1 := abs_le.mpr ht
    nlinarith [abs_nonneg a, abs_nonneg t]
  linarith [(abs_lt.mp habs).1]

private lemma hasFDerivAt_div_step2 {f g : Euc 2 → ℝ} {f' g' : Euc 2 →L[ℝ] ℝ} {u : Euc 2}
    (hf : HasFDerivAt f f' u) (hg : HasFDerivAt g g' u) (hne : g u ≠ 0) :
    HasFDerivAt (fun v => f v / g v)
      (((g u ^ 2)⁻¹) • (g u • f' - f u • g')) u := by
  have hinv : HasFDerivAt (fun v => (g v)⁻¹) ((-(g u ^ 2)⁻¹) • g') u := by
    have h1 := (hasDerivAt_inv hne).hasFDerivAt.comp u hg
    exact h1.congr_fderiv (by ext v; simp [mul_comm])
  have hmul := hf.mul hinv
  have hfun : (fun v => f v / g v) = (fun v => f v * (g v)⁻¹) := funext fun v => div_eq_mul_inv _ _
  rw [hfun]
  refine hmul.congr_fderiv ?_
  ext v; simp only [add_apply, sub_apply, smul_apply, smul_eq_mul]
  field_simp [hne]; ring

private def scale2CLEStep2 (r₀ : ℝ) (hr₀ : r₀ ≠ 0) : Euc 2 ≃L[ℝ] Euc 2 :=
  ({ toFun := fun v => r₀ • v
     invFun := fun v => r₀⁻¹ • v
     left_inv := fun v => inv_smul_smul₀ hr₀ v
     right_inv := fun v => smul_inv_smul₀ hr₀ v
     map_add' := fun a b => smul_add r₀ a b
     map_smul' := fun c a => smul_comm r₀ c a } :
    Euc 2 ≃ₗ[ℝ] Euc 2).toContinuousLinearEquiv

private def sphereEqTransitionStep2 (u : Euc 2) : Euc 2 :=
  WithLp.toLp 2 ![u 0 / ‖u‖ ^ 2, -(u 1 / ‖u‖ ^ 2)]

private lemma sphereEqTransitionStep2_coord {y : SphereS2} (h1 : y.1 2 < 1) (h2 : -1 < y.1 2) :
    sphereEqTransitionStep2 (sphereUPlus y) = sphereUMinus y := by
  have hsq := sphereS2_norm_sq_coords y
  have hp : 0 < 1 + y.1 2 := by linarith
  have hm : 0 < 1 - y.1 2 := by linarith
  have hnorm : ‖sphereUPlus y‖ ^ 2 = (1 - y.1 2) / (1 + y.1 2) := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [sphereUPlus, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one,
      Real.norm_eq_abs, sq_abs]
    field_simp [hp.ne']; nlinarith
  ext i; fin_cases i
  · change (y.1 0 / (1 + y.1 2)) / ‖sphereUPlus y‖ ^ 2 = y.1 0 / (1 - y.1 2)
    rw [hnorm]; field_simp [hp.ne', hm.ne']
  · change -((y.1 1 / (1 + y.1 2)) / ‖sphereUPlus y‖ ^ 2) = -(y.1 1 / (1 - y.1 2))
    rw [hnorm]; field_simp [hp.ne', hm.ne']

lemma reflectX2Euc4CLEStep2_det :
    LinearMap.det (reflectX2Euc4CLEStep2 : Euc4 →L[ℝ] Euc4).toLinearMap = -1 := by
  let b := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
  rw [← LinearMap.det_toMatrix b]
  have hdiag : LinearMap.toMatrix b b (reflectX2Euc4CLEStep2 : Euc4 →L[ℝ] Euc4).toLinearMap =
      Matrix.diagonal ![1, 1, (-1 : ℝ), 1] := by
    ext i j
    dsimp only [b]
    rw [toMatrix_basisFun_apply_step2]
    fin_cases i <;> fin_cases j <;> simp [reflectX2Euc4CLEStep2, EuclideanSpace.single]
  rw [hdiag, Matrix.det_diagonal, Fin.prod_univ_four]
  norm_num

lemma reflectX0Euc3CLE_ne_zero {x : Euc 3} (hx : x ≠ 0) : reflectX0Euc3CLE x ≠ 0 := by
  intro h0
  apply hx
  have := congrArg reflectX0Euc3CLE.symm h0
  simpa using this

/-- **Orientation-Reversed `AnnularCInfFramedSphere`**: composes `S²` with `reflectX0SphereS2`. -/
def AnnularCInfFramedSphere.reverseOrientStep2 {K : Set M}
    (g : AnnularCInfFramedSphere M K) : AnnularCInfFramedSphere M K where
  framing := ⟨fun p => g.framing (reflectX0SphereS2 p.1, p.2),
    g.framing.continuous.comp ((reflectX0SphereS2.continuous.comp continuous_fst).prodMk continuous_snd)⟩
  disjoint_K := g.disjoint_K.mono_left (by rintro _ ⟨⟨w, v⟩, rfl⟩; exact ⟨(reflectX0SphereS2 w, v), rfl⟩)
  locally_injective := fun p => by
    obtain ⟨U, hU_nhds, hU_inj⟩ := g.locally_injective (reflectX0SphereS2 p.1, p.2)
    let f : SphereS2 × ClosedD2 → SphereS2 × ClosedD2 := fun q => (reflectX0SphereS2 q.1, q.2)
    have hf_cont : Continuous f := (reflectX0SphereS2.continuous.comp continuous_fst).prodMk continuous_snd
    refine ⟨f ⁻¹' U, hf_cont.continuousAt.preimage_mem_nhds hU_nhds, fun a ha b hb hEq => ?_⟩
    have h1 := hU_inj ha hb hEq
    exact Prod.ext (reflectX0SphereS2.injective (by simpa [f] using congrArg Prod.fst h1))
      (by simpa [f] using congrArg Prod.snd h1)
  extMap := fun p => g.extMap (reflectX0Euc3CLE p.1, p.2)
  contMDiffOn_extMap :=
    g.contMDiffOn_extMap.comp
      ((reflectX0Euc3CLE.contDiff.comp contDiff_fst).prodMk contDiff_snd).contMDiff.contMDiffOn
      (fun _ hp => ⟨reflectX0Euc3CLE_ne_zero hp.1, trivial⟩)
  extMap_eq := fun w v => g.extMap_eq (reflectX0SphereS2 w) v

@[simp] lemma AnnularCInfFramedSphere.reverseOrient_coreStep2 {K : Set M}
    (g : AnnularCInfFramedSphere M K) (w : SphereS2) :
    g.reverseOrientStep2.core w = g.core (reflectX0SphereS2 w) := rfl

lemma AnnularCInfFramedSphere.reverseOrient_range_framingStep2 {K : Set M}
    (g : AnnularCInfFramedSphere M K) :
    Set.range g.reverseOrientStep2.framing = Set.range g.framing := by
  ext m; constructor
  · rintro ⟨⟨w, v⟩, rfl⟩; exact ⟨(reflectX0SphereS2 w, v), rfl⟩
  · rintro ⟨⟨w, v⟩, rfl⟩; refine ⟨(reflectX0SphereS2 w, v), ?_⟩
    change g.framing (reflectX0SphereS2 (reflectX0SphereS2 w), v) = g.framing (w, v)
    rw [show reflectX0SphereS2 (reflectX0SphereS2 w) = w from reflectX0SphereS2.left_inv w]

lemma AnnularCInfFramedSphere.reverseOrient_framing_injStep2 {K : Set M}
    {g : AnnularCInfFramedSphere M K} (hg : Function.Injective g.framing) :
    Function.Injective g.reverseOrientStep2.framing := fun a b hEq => by
  have h1 := hg hEq
  exact Prod.ext (reflectX0SphereS2.injective (congrArg Prod.fst h1)) (by simpa using congrArg Prod.snd h1)

private lemma sphereLocalCoord4D_reflectX0 (y : SphereS2) :
    reflectX0Euc2CLEStep2 (sphereLocalCoord4D y) = sphereLocalCoord4D (reflectX0SphereS2 y) := by
  have hy2 : (reflectX0SphereS2 y).1 2 = y.1 2 := by simp [reflectX0SphereS2, reflectX0Euc3CLE]
  by_cases hy : 0 ≤ y.1 2
  · ext j; match j with
    | 0 => simp [reflectX0Euc2CLEStep2, sphereLocalCoord4D, reflectX0SphereS2, reflectX0Euc3CLE, hy, neg_div]
    | 1 => simp [reflectX0Euc2CLEStep2, sphereLocalCoord4D, reflectX0SphereS2, reflectX0Euc3CLE, hy]
  · ext j; match j with
    | 0 => simp [reflectX0Euc2CLEStep2, sphereLocalCoord4D, reflectX0SphereS2, reflectX0Euc3CLE, hy, neg_div]
    | 1 => simp [reflectX0Euc2CLEStep2, sphereLocalCoord4D, reflectX0SphereS2, reflectX0Euc3CLE, hy]

private lemma sphereLocalParam4D_reflectX0 (y : SphereS2) (u : Euc 2) :
    reflectX0Euc3CLE (sphereLocalParam4D y u) =
      sphereLocalParam4D (reflectX0SphereS2 y) (reflectX0Euc2CLEStep2 u) := by
  have hy2 : (reflectX0SphereS2 y).1 2 = y.1 2 := by simp [reflectX0SphereS2, reflectX0Euc3CLE]
  have hrx0 : (reflectX0Euc2CLEStep2 u) 0 = -u 0 := by simp [reflectX0Euc2CLEStep2]
  have hrx1 : (reflectX0Euc2CLEStep2 u) 1 = u 1 := by simp [reflectX0Euc2CLEStep2]
  by_cases hy : 0 ≤ y.1 2
  · have hden : stereoDenom (reflectX0Euc2CLEStep2 u) = stereoDenom u := by
      simp [stereoDenom, reflectX0Euc2CLEStep2]
    ext i; match i with
    | 0 => simp [sphereLocalParam4D, hy, hy2, sphereS2HemispherePlus, reflectX0Euc3CLE, hden, hrx0, neg_div]
    | 1 => simp [sphereLocalParam4D, hy, hy2, sphereS2HemispherePlus, reflectX0Euc3CLE, hden, hrx1]
    | 2 => simp [sphereLocalParam4D, hy, hy2, sphereS2HemispherePlus, reflectX0Euc3CLE, hden, hrx0, hrx1]
  · have hden : stereoDenom (WithLp.toLp 2 ![(reflectX0Euc2CLEStep2 u) 0, -(reflectX0Euc2CLEStep2 u) 1]) =
        stereoDenom (WithLp.toLp 2 ![u 0, -u 1]) := by
      simp [stereoDenom, reflectX0Euc2CLEStep2]
    have hrx3 : ∀ w : Euc 3, reflectX0Euc3CLE w = WithLp.toLp 2 ![-w 0, w 1, w 2] := fun _ => rfl
    ext i; match i with
    | 0 =>
      rw [hrx3]
      simp only [sphereLocalParam4D, hy, hy2, ↓reduceIte, sphereS2HemisphereMinusOriented,
        sphereS2HemisphereMinus, WithLp.ofLp_toLp, Matrix.cons_val_zero]
      rw [hden, hrx0]; ring
    | 1 =>
      rw [hrx3]
      simp only [sphereLocalParam4D, hy, hy2, ↓reduceIte, sphereS2HemisphereMinusOriented,
        sphereS2HemisphereMinus, WithLp.ofLp_toLp, Matrix.cons_val_one, Matrix.cons_val_zero]
      rw [hden, hrx1]
    | 2 =>
      rw [hrx3]
      simp only [sphereLocalParam4D, hy, hy2, ↓reduceIte, sphereS2HemisphereMinusOriented,
        sphereS2HemisphereMinus, WithLp.ofLp_toLp, Matrix.cons_val_two, Matrix.tail_cons,
        Matrix.head_cons, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [hden, hrx0, hrx1]; ring

lemma AnnularCInfFramedSphere.reverseOrient_isRegularStep2 {K : Set M}
    {g : AnnularCInfFramedSphere M K} (hg : g.IsRegular) :
    g.reverseOrientStep2.IsRegular := by
  intro θ
  let R4 : Euc4 ≃L[ℝ] Euc4 :=
    euc4ProdCLEStep2.trans ((reflectX0Euc2CLEStep2.prodCongr (ContinuousLinearEquiv.refl ℝ (Euc 2))).trans
      euc4ProdCLEStep2.symm)
  have hcomp : chartAt Euc4 (g.reverseOrientStep2.core θ) ∘ annularLocalFramedMap4D g.reverseOrientStep2 θ =
      (chartAt Euc4 (g.core (reflectX0SphereS2 θ)) ∘ annularLocalFramedMap4D g (reflectX0SphereS2 θ)) ∘ R4 := by
    funext z
    change chartAt Euc4 (g.core (reflectX0SphereS2 θ))
        (g.extMap (reflectX0Euc3CLE (sphereLocalParam4D θ (euc4ToEuc2Prod z).1), (euc4ToEuc2Prod z).2)) =
      chartAt Euc4 (g.core (reflectX0SphereS2 θ))
        (g.extMap (sphereLocalParam4D (reflectX0SphereS2 θ) (euc4ToEuc2Prod (R4 z)).1, (euc4ToEuc2Prod (R4 z)).2))
    have hR4 : euc4ToEuc2Prod (R4 z) = (reflectX0Euc2CLEStep2 (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2) := by
      change euc4ProdCLEStep2 (R4 z) = _; simp [R4, euc4ProdCLEStep2]
    rw [hR4, sphereLocalParam4D_reflectX0]
  have hpt : R4 (euc2ProdToEuc4 (sphereLocalCoord4D θ, (0 : Euc 2))) =
      euc2ProdToEuc4 (sphereLocalCoord4D (reflectX0SphereS2 θ), (0 : Euc 2)) := by
    apply euc4ProdCLEStep2.injective
    have hR4 : euc4ProdCLEStep2 (R4 (euc2ProdToEuc4 (sphereLocalCoord4D θ, (0 : Euc 2)))) =
        (reflectX0Euc2CLEStep2 (sphereLocalCoord4D θ), (0 : Euc 2)) := by
      simp [R4, euc4ProdCLEStep2, euc4ToEuc2Prod_euc2ProdToEuc4]
    rw [hR4, sphereLocalCoord4D_reflectX0]
    simp [euc4ProdCLEStep2, euc4ToEuc2Prod_euc2ProdToEuc4]
  rw [hcomp, R4.comp_right_fderiv, hpt]
  exact (hg (reflectX0SphereS2 θ)).comp R4.bijective

/-- **Exact Orientation-Reversal Sign Flip on the Right for `AnnularCInfFramedSphere`**: -/
theorem manifoldTransverseSign4D_annular_reverseOrient_rightStep2
    (orient : SmoothOrientation4D M) {K : Set M}
    (g : AnnularCInfFramedSphere M K) (α : Euc 2 → M) (x : Euc 2) (y : SphereS2) :
    manifoldTransverseSign4D orient α (annularLocalCoreMap4D g.reverseOrientStep2 y)
      x (sphereLocalCoord4D y) =
    -manifoldTransverseSign4D orient α (annularLocalCoreMap4D g (reflectX0SphereS2 y))
      x (sphereLocalCoord4D (reflectX0SphereS2 y)) := by
  have hmap : annularLocalCoreMap4D g.reverseOrientStep2 y =
      annularLocalCoreMap4D g (reflectX0SphereS2 y) ∘ reflectX0Euc2CLEStep2 := by
    funext u
    change g.extMap (reflectX0Euc3CLE (sphereLocalParam4D y u), 0) =
      g.extMap (sphereLocalParam4D (reflectX0SphereS2 y) (reflectX0Euc2CLEStep2 u), 0)
    rw [sphereLocalParam4D_reflectX0]
  dsimp only [manifoldTransverseSign4D]
  rw [← mul_neg]
  congr 1
  let e := chartAt Euc4 (α x)
  have hcomp_eq : e ∘ annularLocalCoreMap4D g.reverseOrientStep2 y =
      (e ∘ annularLocalCoreMap4D g (reflectX0SphereS2 y)) ∘ reflectX0Euc2CLEStep2 := by
    rw [hmap]; rfl
  have hfd_eq : fderiv ℝ (e ∘ annularLocalCoreMap4D g.reverseOrientStep2 y) (sphereLocalCoord4D y) =
      (fderiv ℝ (e ∘ annularLocalCoreMap4D g (reflectX0SphereS2 y))
        (sphereLocalCoord4D (reflectX0SphereS2 y))).comp (reflectX0Euc2CLEStep2 : Euc 2 →L[ℝ] Euc 2) := by
    rw [hcomp_eq, reflectX0Euc2CLEStep2.comp_right_fderiv, sphereLocalCoord4D_reflectX0]
  have htd_eq : transverseDiffMap (show 2 + 2 = 4 by norm_num) (e ∘ α)
        (e ∘ annularLocalCoreMap4D g.reverseOrientStep2 y) x (sphereLocalCoord4D y) =
      (transverseDiffMap (show 2 + 2 = 4 by norm_num) (e ∘ α)
        (e ∘ annularLocalCoreMap4D g (reflectX0SphereS2 y)) x
        (sphereLocalCoord4D (reflectX0SphereS2 y))).comp (reflectX2Euc4CLEStep2 : Euc4 →L[ℝ] Euc4) := by
    refine ContinuousLinearMap.ext fun v => ?_
    change fderiv ℝ (e ∘ α) x (projLeft _ v) +
        fderiv ℝ (e ∘ annularLocalCoreMap4D g.reverseOrientStep2 y) (sphereLocalCoord4D y) (projRight _ v) =
      fderiv ℝ (e ∘ α) x (projLeft _ (reflectX2Euc4CLEStep2 v)) +
        fderiv ℝ (e ∘ annularLocalCoreMap4D g (reflectX0SphereS2 y))
          (sphereLocalCoord4D (reflectX0SphereS2 y)) (projRight _ (reflectX2Euc4CLEStep2 v))
    have hRef : reflectX2Euc4CLEStep2 v =
        prodEucEquiv (show 2 + 2 = 4 by norm_num)
          (projLeft (show 2 + 2 = 4 by norm_num) v,
           reflectX0Euc2CLEStep2 (projRight (show 2 + 2 = 4 by norm_num) v)) := by
      have hv := (prodEucEquiv_projLeft_projRight (show 2 + 2 = 4 by norm_num) v).symm
      set a := projLeft (show 2 + 2 = 4 by norm_num) v
      set b := projRight (show 2 + 2 = 4 by norm_num) v
      have h0 : prodEucEquiv (show 2 + 2 = 4 by norm_num) (a, b) 0 = a 0 :=
        prodEucEquiv_apply_castAdd _ (a, b) 0
      have h1 : prodEucEquiv (show 2 + 2 = 4 by norm_num) (a, b) 1 = a 1 :=
        prodEucEquiv_apply_castAdd _ (a, b) 1
      have h2 : prodEucEquiv (show 2 + 2 = 4 by norm_num) (a, b) 2 = b 0 :=
        prodEucEquiv_apply_natAdd _ (a, b) 0
      have h3 : prodEucEquiv (show 2 + 2 = 4 by norm_num) (a, b) 3 = b 1 :=
        prodEucEquiv_apply_natAdd _ (a, b) 1
      have h0' : prodEucEquiv (show 2 + 2 = 4 by norm_num) (a, reflectX0Euc2CLEStep2 b) 0 = a 0 :=
        prodEucEquiv_apply_castAdd _ (a, reflectX0Euc2CLEStep2 b) 0
      have h1' : prodEucEquiv (show 2 + 2 = 4 by norm_num) (a, reflectX0Euc2CLEStep2 b) 1 = a 1 :=
        prodEucEquiv_apply_castAdd _ (a, reflectX0Euc2CLEStep2 b) 1
      have h2' : prodEucEquiv (show 2 + 2 = 4 by norm_num) (a, reflectX0Euc2CLEStep2 b) 2 = -(b 0) :=
        prodEucEquiv_apply_natAdd _ (a, reflectX0Euc2CLEStep2 b) 0
      have h3' : prodEucEquiv (show 2 + 2 = 4 by norm_num) (a, reflectX0Euc2CLEStep2 b) 3 = b 1 :=
        prodEucEquiv_apply_natAdd _ (a, reflectX0Euc2CLEStep2 b) 1
      ext i; match i with
      | 0 => rw [h0']; change v 0 = a 0; rw [← h0, hv]
      | 1 => rw [h1']; change v 1 = a 1; rw [← h1, hv]
      | 2 => rw [h2']; change -(v 2) = -(b 0); rw [← h2, hv]
      | 3 => rw [h3']; change v 3 = b 1; rw [← h3, hv]
    have hL : projLeft (show 2 + 2 = 4 by norm_num) (reflectX2Euc4CLEStep2 v) =
        projLeft (show 2 + 2 = 4 by norm_num) v := by
      rw [hRef, projLeft_prodEucEquiv]
    have hR : projRight (show 2 + 2 = 4 by norm_num) (reflectX2Euc4CLEStep2 v) =
        reflectX0Euc2CLEStep2 (projRight (show 2 + 2 = 4 by norm_num) v) := by
      rw [hRef, projRight_prodEucEquiv]
    rw [hfd_eq, hL, hR]; rfl
  have hdet_eq : LinearMap.det (transverseDiffMap (show 2 + 2 = 4 by norm_num) (e ∘ α)
        (e ∘ annularLocalCoreMap4D g.reverseOrientStep2 y) x (sphereLocalCoord4D y)).toLinearMap =
      -LinearMap.det (transverseDiffMap (show 2 + 2 = 4 by norm_num) (e ∘ α)
        (e ∘ annularLocalCoreMap4D g (reflectX0SphereS2 y)) x
        (sphereLocalCoord4D (reflectX0SphereS2 y))).toLinearMap := by
    rw [htd_eq]
    change LinearMap.det ((transverseDiffMap (show 2 + 2 = 4 by norm_num) (e ∘ α)
        (e ∘ annularLocalCoreMap4D g (reflectX0SphereS2 y)) x
        (sphereLocalCoord4D (reflectX0SphereS2 y))).toLinearMap.comp
      (reflectX2Euc4CLEStep2 : Euc4 →L[ℝ] Euc4).toLinearMap) = _
    rw [LinearMap.det_comp, reflectX2Euc4CLEStep2_det]; ring
  unfold transverseSign
  rw [hdet_eq]
  set d := LinearMap.det (transverseDiffMap (show 2 + 2 = 4 by norm_num) (e ∘ α)
    (e ∘ annularLocalCoreMap4D g (reflectX0SphereS2 y)) x
    (sphereLocalCoord4D (reflectX0SphereS2 y))).toLinearMap
  rcases lt_trichotomy d 0 with hlt | heq | hgt
  · have h1 : 0 < -d := by linarith
    have h2 : ¬ (0 < d) := by linarith
    simp [h1, h2, hlt]
  · rw [heq]; simp
  · have h1 : ¬ (0 < -d) := by linarith
    have h2 : -d < 0 := by linarith
    simp [h1, h2, hgt]

/-- **Exact Orientation-Reversal Sign Flip for `annularSphereAlgInter` (Right Argument)**. -/
theorem annularSphereAlgInter_reverseOrient_rightStep2 (orient : SmoothOrientation4D M) {K₁ K₂ : Set M}
    (S : AnnularCInfFramedSphere M K₁) (T : AnnularCInfFramedSphere M K₂)
    (hfin : {p : SphereS2 × SphereS2 | S.core p.1 = T.core p.2}.Finite) :
    ∃ hfinR : {p : SphereS2 × SphereS2 | S.core p.1 = T.reverseOrientStep2.core p.2}.Finite,
      annularSphereAlgInter orient S T.reverseOrientStep2 hfinR =
        -(annularSphereAlgInter orient S T hfin) := by
  let eRef : ↥{p : SphereS2 × SphereS2 | S.core p.1 = T.reverseOrientStep2.core p.2} ≃
      ↥{p : SphereS2 × SphereS2 | S.core p.1 = T.core p.2} :=
    { toFun := fun p => ⟨(p.1.1, reflectX0SphereS2 p.1.2), p.2⟩
      invFun := fun q => ⟨(q.1.1, reflectX0SphereS2 q.1.2), by
        change S.core q.1.1 = T.core (reflectX0SphereS2 (reflectX0SphereS2 q.1.2))
        rw [show reflectX0SphereS2 (reflectX0SphereS2 q.1.2) = q.1.2 from reflectX0SphereS2.left_inv _]
        exact q.2⟩
      left_inv := fun p => Subtype.ext (Prod.ext rfl (reflectX0SphereS2.left_inv _))
      right_inv := fun q => Subtype.ext (Prod.ext rfl (reflectX0SphereS2.left_inv _)) }
  have := hfin.to_subtype
  have hfinR : {p : SphereS2 × SphereS2 | S.core p.1 = T.reverseOrientStep2.core p.2}.Finite :=
    Set.finite_coe_iff.mp (Finite.of_equiv _ eRef.symm)
  refine ⟨hfinR, ?_⟩
  unfold annularSphereAlgInter
  have hcomp := @Equiv.sum_comp _ _ ℤ hfinR.fintype hfin.fintype inferInstance eRef
    (fun q : ↥{p : SphereS2 × SphereS2 | S.core p.1 = T.core p.2} =>
      manifoldTransverseSign4D orient (annularLocalCoreMap4D S q.1.1) (annularLocalCoreMap4D T q.1.2)
        (sphereLocalCoord4D q.1.1) (sphereLocalCoord4D q.1.2))
  rw [← hcomp, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro p _
  exact manifoldTransverseSign4D_annular_reverseOrient_rightStep2 orient T
    (annularLocalCoreMap4D S p.1.1) (sphereLocalCoord4D p.1.1) p.1.2

/-- **Exact Orientation-Reversal Sign Flip for `annularSphereAlgInter` (Left Argument)**. -/
theorem annularSphereAlgInter_reverseOrient_leftStep2 (orient : SmoothOrientation4D M) {K₁ K₂ : Set M}
    (S : AnnularCInfFramedSphere M K₁) (T : AnnularCInfFramedSphere M K₂)
    (hfin : {p : SphereS2 × SphereS2 | S.core p.1 = T.core p.2}.Finite) :
    ∃ hfinR : {p : SphereS2 × SphereS2 | S.reverseOrientStep2.core p.1 = T.core p.2}.Finite,
      annularSphereAlgInter orient S.reverseOrientStep2 T hfinR =
        -(annularSphereAlgInter orient S T hfin) := by
  obtain ⟨hfinS, hS⟩ := annularSphereAlgInter_comm orient S T hfin
  obtain ⟨hfinR1, hR1⟩ := annularSphereAlgInter_reverseOrient_rightStep2 orient T S hfinS
  obtain ⟨hfinR2, hR2⟩ := annularSphereAlgInter_comm orient T S.reverseOrientStep2 hfinR1
  refine ⟨hfinR2, ?_⟩
  rw [hR2, hR1, hS]

end AnnularAlgInter

/-! ## Part 2 — Normal Frame Operations (`shiftFrameStep2`, `flipNormalFrame`, `rotNormalFrame`) -/

section AnnularFrameOps

/-- **Shifted-Frame Parallel Pushoff / Shrunk Tube `AnnularCInfFramedSphere`**. -/
def AnnularCInfFramedSphere.shiftFrameStep2 {K : Set M}
    (g : AnnularCInfFramedSphere M K)
    (v₀ : Euc 2) (r₀ : ℝ) (hr₀ : 0 < r₀) (hball : ‖v₀‖ + r₀ ≤ 1) :
    AnnularCInfFramedSphere M K :=
  let hmem : ∀ v : ClosedD2, v₀ + r₀ • v.1 ∈ ClosedD2 := fun v => by
    change v₀ + r₀ • v.1 ∈ Metric.closedBall (0 : Euc 2) 1
    rw [mem_closedBall_zero_iff]
    calc ‖v₀ + r₀ • v.1‖ ≤ ‖v₀‖ + ‖r₀ • v.1‖ := norm_add_le _ _
      _ = ‖v₀‖ + r₀ * ‖v.1‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr₀]
      _ ≤ ‖v₀‖ + r₀ * 1 := by nlinarith [mem_closedBall_zero_iff.mp v.2, hr₀]
      _ ≤ 1 := by linarith
  let f : SphereS2 × ClosedD2 → SphereS2 × ClosedD2 := fun q => (q.1, ⟨v₀ + r₀ • q.2.1, hmem q.2⟩)
  have hf_cont : Continuous f := continuous_fst.prodMk
    ((continuous_const.add ((continuous_subtype_val.comp continuous_snd).const_smul r₀)).subtype_mk
      (fun q => hmem q.2))
  { framing := ⟨fun p => g.framing (f p), g.framing.continuous.comp hf_cont⟩
    disjoint_K := g.disjoint_K.mono_left (by rintro _ ⟨p, rfl⟩; exact ⟨f p, rfl⟩)
    locally_injective := fun p => by
      obtain ⟨U, hU_nhds, hU_inj⟩ := g.locally_injective (f p)
      refine ⟨f ⁻¹' U, hf_cont.continuousAt.preimage_mem_nhds hU_nhds, fun a ha b hb hEq => ?_⟩
      have h1 : f a = f b := hU_inj ha hb hEq
      have h2 : a.1 = b.1 := by simpa [f] using congrArg Prod.fst h1
      have h3 : v₀ + r₀ • a.2.1 = v₀ + r₀ • b.2.1 := congrArg (fun q : SphereS2 × ClosedD2 => q.2.1) h1
      exact Prod.ext h2 (Subtype.ext (smul_right_injective (Euc 2) hr₀.ne' (add_left_cancel h3)))
    extMap := fun p => g.extMap (p.1, v₀ + r₀ • p.2)
    contMDiffOn_extMap :=
      g.contMDiffOn_extMap.comp
        (contDiff_fst.prodMk (contDiff_const.add (contDiff_snd.const_smul r₀)) :
          ContDiff ℝ ∞ (fun p : Euc 3 × Euc 2 => (p.1, v₀ + r₀ • p.2))).contMDiff.contMDiffOn
        (fun _ hp => ⟨hp.1, trivial⟩)
    extMap_eq := fun w v => g.extMap_eq w ⟨v₀ + r₀ • v.1, hmem v⟩ }

lemma AnnularCInfFramedSphere.shiftFrame_core_eq_parallelPushoffStep2 {K : Set M}
    (g : AnnularCInfFramedSphere M K)
    (v₀ : Euc 2) (r₀ : ℝ) (hr₀ : 0 < r₀) (hball : ‖v₀‖ + r₀ ≤ 1) :
    (g.shiftFrameStep2 v₀ r₀ hr₀ hball).core =
      g.parallelPushoff ⟨v₀, mem_closedBall_zero_iff.mpr (by linarith)⟩ := by
  apply ContinuousMap.ext; intro w
  change g.framing (w, ⟨v₀ + r₀ • 0, _⟩) = g.framing (w, ⟨v₀, _⟩)
  congr 2; apply Subtype.ext; simp

lemma AnnularCInfFramedSphere.shiftFrame_zero_coreStep2 {K : Set M}
    (g : AnnularCInfFramedSphere M K) (r₀ : ℝ) (hr₀ : 0 < r₀) (hball : ‖(0 : Euc 2)‖ + r₀ ≤ 1) :
    (g.shiftFrameStep2 0 r₀ hr₀ hball).core = g.core := by
  apply ContinuousMap.ext; intro w
  change g.framing (w, ⟨0 + r₀ • 0, _⟩) = g.framing (w, ⟨0, _⟩)
  congr 2; apply Subtype.ext; simp

lemma AnnularCInfFramedSphere.shiftFrame_zero_localCoreMapStep2 {K : Set M}
    (g : AnnularCInfFramedSphere M K) (r₀ : ℝ) (hr₀ : 0 < r₀) (hball : ‖(0 : Euc 2)‖ + r₀ ≤ 1)
    (θ : SphereS2) :
    annularLocalCoreMap4D (g.shiftFrameStep2 0 r₀ hr₀ hball) θ = annularLocalCoreMap4D g θ := by
  funext u; simp [annularLocalCoreMap4D, AnnularCInfFramedSphere.shiftFrameStep2]

lemma AnnularCInfFramedSphere.shiftFrame_range_subsetStep2 {K : Set M}
    (g : AnnularCInfFramedSphere M K)
    (v₀ : Euc 2) (r₀ : ℝ) (hr₀ : 0 < r₀) (hball : ‖v₀‖ + r₀ ≤ 1) :
    Set.range (g.shiftFrameStep2 v₀ r₀ hr₀ hball).framing ⊆ Set.range g.framing := by
  rintro _ ⟨⟨w, v⟩, rfl⟩; exact ⟨_, rfl⟩

lemma AnnularCInfFramedSphere.shiftFrame_framing_injStep2 {K : Set M}
    {g : AnnularCInfFramedSphere M K} (hg : Function.Injective g.framing)
    (v₀ : Euc 2) (r₀ : ℝ) (hr₀ : 0 < r₀) (hball : ‖v₀‖ + r₀ ≤ 1) :
    Function.Injective (g.shiftFrameStep2 v₀ r₀ hr₀ hball).framing := fun a b hEq => by
  dsimp only [AnnularCInfFramedSphere.shiftFrameStep2, ContinuousMap.coe_mk] at hEq
  have h1 := hg hEq
  have h2 : a.1 = b.1 := by simpa using congrArg Prod.fst h1
  have h3 : v₀ + r₀ • a.2.1 = v₀ + r₀ • b.2.1 := congrArg (fun q : SphereS2 × ClosedD2 => q.2.1) h1
  exact Prod.ext h2 (Subtype.ext (smul_right_injective (Euc 2) hr₀.ne' (add_left_cancel h3)))

lemma AnnularCInfFramedSphere.shiftFrame_disjoint_of_sepStep2 {K : Set M}
    {g : AnnularCInfFramedSphere M K} (hg : Function.Injective g.framing)
    {v₁ v₂ : Euc 2} {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (hb₁ : ‖v₁‖ + r₁ ≤ 1) (hb₂ : ‖v₂‖ + r₂ ≤ 1) (hsep : r₁ + r₂ < ‖v₁ - v₂‖) :
    Disjoint (Set.range (g.shiftFrameStep2 v₁ r₁ hr₁ hb₁).framing)
             (Set.range (g.shiftFrameStep2 v₂ r₂ hr₂ hb₂).framing) := by
  rw [Set.disjoint_left]
  rintro _ ⟨⟨w₁, u₁⟩, rfl⟩ ⟨⟨w₂, u₂⟩, hEq⟩
  dsimp only [AnnularCInfFramedSphere.shiftFrameStep2, ContinuousMap.coe_mk] at hEq
  have h1 := hg hEq.symm
  have h2 : v₁ + r₁ • u₁.1 = v₂ + r₂ • u₂.1 := congrArg (fun q : SphereS2 × ClosedD2 => q.2.1) h1
  have hdiff : v₁ - v₂ = r₂ • u₂.1 - r₁ • u₁.1 := by
    have := congrArg (fun x : Euc 2 => x - v₂ - r₁ • u₁.1) h2
    simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using this
  have hle : ‖v₁ - v₂‖ ≤ r₁ + r₂ := by
    rw [hdiff]
    calc ‖r₂ • u₂.1 - r₁ • u₁.1‖ ≤ ‖r₂ • u₂.1‖ + ‖r₁ • u₁.1‖ := norm_sub_le _ _
      _ = r₂ * ‖u₂.1‖ + r₁ * ‖u₁.1‖ := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hr₁, abs_of_pos hr₂]
      _ ≤ r₂ * 1 + r₁ * 1 := by
          nlinarith [mem_closedBall_zero_iff.mp u₁.2, mem_closedBall_zero_iff.mp u₂.2, hr₁, hr₂]
      _ = r₁ + r₂ := by ring
  linarith

-- Helper: chart transition `c₂ ∘ c₁.symm` has bijective `fderiv` at `c₁ p`.
omit [IsManifold (𝓘(ℝ, Euc4)) ∞ M] in
lemma chartTransition_bijective_fderiv
    (e₁ e₂ : OpenPartialHomeomorph M Euc4)
    (he₁ : e₁ ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ M)
    (he₂ : e₂ ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ M)
    {p : M} (hp₁ : p ∈ e₁.source) (hp₂ : p ∈ e₂.source) :
    Function.Bijective (fderiv ℝ (e₂ ∘ e₁.symm) (e₁ p)) := by
  let τ : Euc4 → Euc4 := e₂ ∘ e₁.symm
  let τ_inv : Euc4 → Euc4 := e₁ ∘ e₂.symm
  have hτ_cd : ContDiffAt ℝ ∞ τ (e₁ p) :=
    contMDiffAt_iff_contDiffAt.mp <|
      ((contMDiffOn_of_mem_maximalAtlas he₂).contMDiffAt (e₂.open_source.mem_nhds
        (by rw [e₁.left_inv hp₁]; exact hp₂))).comp (e₁ p)
        ((contMDiffOn_symm_of_mem_maximalAtlas he₁).contMDiffAt
          (e₁.open_target.mem_nhds (e₁.map_source hp₁)))
  have hτinv_cd : ContDiffAt ℝ ∞ τ_inv (e₂ p) :=
    contMDiffAt_iff_contDiffAt.mp <|
      ((contMDiffOn_of_mem_maximalAtlas he₁).contMDiffAt (e₁.open_source.mem_nhds
        (by rw [e₂.left_inv hp₂]; exact hp₁))).comp (e₂ p)
        ((contMDiffOn_symm_of_mem_maximalAtlas he₂).contMDiffAt
          (e₂.open_target.mem_nhds (e₂.map_source hp₂)))
  have hτ_pt : τ (e₁ p) = e₂ p := congrArg e₂ (e₁.left_inv hp₁)
  have hleft : (τ_inv ∘ τ) =ᶠ[𝓝 (e₁ p)] id := by
    have hO : IsOpen (e₁.target ∩ e₁.symm ⁻¹' e₂.source) :=
      e₁.continuousOn_symm.isOpen_inter_preimage e₁.open_target e₂.open_source
    filter_upwards [hO.mem_nhds ⟨e₁.map_source hp₁, by
      change e₁.symm (e₁ p) ∈ e₂.source; rw [e₁.left_inv hp₁]; exact hp₂⟩] with u hu
    change e₁ (e₂.symm (e₂ (e₁.symm u))) = u
    rw [e₂.left_inv hu.2, e₁.right_inv hu.1]
  have hcomp := fderiv_comp (e₁ p)
    (by rw [hτ_pt]; exact hτinv_cd.differentiableAt (by simp))
    (hτ_cd.differentiableAt (by simp))
  have hid : fderiv ℝ (τ_inv ∘ τ) (e₁ p) = ContinuousLinearMap.id ℝ Euc4 := by
    rw [hleft.fderiv_eq, (hasFDerivAt_id (e₁ p)).fderiv]
  have hinj : Function.Injective (fderiv ℝ τ (e₁ p)) := fun u₁ u₂ hEq => by
    have h1 := congrArg (fderiv ℝ τ_inv (τ (e₁ p))) hEq
    change ((fderiv ℝ τ_inv (τ (e₁ p))).comp (fderiv ℝ τ (e₁ p))) u₁ =
      ((fderiv ℝ τ_inv (τ (e₁ p))).comp (fderiv ℝ τ (e₁ p))) u₂ at h1
    rw [← hcomp, hid] at h1
    exact h1
  exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩

lemma AnnularCInfFramedSphere.shiftFrame_zero_isRegularStep2 {K : Set M}
    {g : AnnularCInfFramedSphere M K} (hg : g.IsRegular)
    (r₀ : ℝ) (hr₀ : 0 < r₀) (hball : ‖(0 : Euc 2)‖ + r₀ ≤ 1) :
    (g.shiftFrameStep2 0 r₀ hr₀ hball).IsRegular := by
  intro θ
  let S4 : Euc4 ≃L[ℝ] Euc4 :=
    euc4ProdCLEStep2.trans
      (((ContinuousLinearEquiv.refl ℝ (Euc 2)).prodCongr
        (scale2CLEStep2 r₀ hr₀.ne')).trans euc4ProdCLEStep2.symm)
  have hcore : (g.shiftFrameStep2 0 r₀ hr₀ hball).core θ = g.core θ := by
    rw [g.shiftFrame_zero_coreStep2 r₀ hr₀ hball]
  have hcomp : chartAt Euc4 ((g.shiftFrameStep2 0 r₀ hr₀ hball).core θ) ∘
      annularLocalFramedMap4D (g.shiftFrameStep2 0 r₀ hr₀ hball) θ =
      (chartAt Euc4 (g.core θ) ∘ annularLocalFramedMap4D g θ) ∘ S4 := by
    funext z
    rw [hcore]
    have hS4 : euc4ToEuc2Prod (S4 z) = ((euc4ToEuc2Prod z).1, r₀ • (euc4ToEuc2Prod z).2) := by
      change euc4ProdCLEStep2 (S4 z) = _; simp [S4, euc4ProdCLEStep2, scale2CLEStep2]
    change chartAt Euc4 (g.core θ)
        (g.extMap (sphereLocalParam4D θ (euc4ToEuc2Prod z).1, 0 + r₀ • (euc4ToEuc2Prod z).2)) =
      chartAt Euc4 (g.core θ)
        (g.extMap (sphereLocalParam4D θ (euc4ToEuc2Prod (S4 z)).1, (euc4ToEuc2Prod (S4 z)).2))
    rw [hS4, zero_add]
  have hpt : S4 (euc2ProdToEuc4 (sphereLocalCoord4D θ, (0 : Euc 2))) =
      euc2ProdToEuc4 (sphereLocalCoord4D θ, (0 : Euc 2)) := by
    apply euc4ProdCLEStep2.injective
    simp [S4, euc4ProdCLEStep2, scale2CLEStep2, euc4ToEuc2Prod_euc2ProdToEuc4]
  rw [hcomp, S4.comp_right_fderiv, hpt]
  exact (hg θ).comp S4.bijective

private lemma contDiffAt_sphereLocalInv4D_of_mem {θ₀ : SphereS2} {w : Euc 3}
    (hw : if 0 ≤ θ₀.1 2 then -1 < w 2 else w 2 < 1) :
    ContDiffAt ℝ ∞ (sphereLocalInv4D θ₀) w := by
  have hc : ∀ j : Fin 3, ContDiffAt ℝ ∞ (fun x : Euc 3 => x j) w := fun j =>
    (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.contDiffAt
  unfold sphereLocalInv4D
  split_ifs with h
  · rw [ite_eq_left h] at hw
    have hd : (1 : ℝ) + w 2 ≠ 0 := by linarith
    have h0 := (hc 0).div (contDiffAt_const.add (hc 2)) hd
    have h1 := (hc 1).div (contDiffAt_const.add (hc 2)) hd
    exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.contDiffAt.comp w
      (contDiffAt_pi.mpr fun i => by fin_cases i; exact h0; exact h1)
  · rw [ite_eq_right h] at hw
    have hd : (1 : ℝ) - w 2 ≠ 0 := by linarith
    have h0 := (hc 0).div (contDiffAt_const.sub (hc 2)) hd
    have h1 := ((hc 1).div (contDiffAt_const.sub (hc 2)) hd).neg
    exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.contDiffAt.comp w
      (contDiffAt_pi.mpr fun i => by fin_cases i; exact h0; exact h1)

private lemma sphereLocalInv4D_sphereLocalParam4D_near {θ₀ θ : SphereS2}
    (hhemi : if 0 ≤ θ₀.1 2 then -1 / 2 < θ.1 2 else θ.1 2 < 1 / 2) :
    let ψ : Euc 2 → Euc 2 := fun u => sphereLocalInv4D θ₀ (sphereLocalParam4D θ u)
    let ψ_inv : Euc 2 → Euc 2 := fun u => sphereLocalInv4D θ (sphereLocalParam4D θ₀ u)
    ContDiffAt ℝ ∞ ψ (sphereLocalCoord4D θ) ∧
    ContDiffAt ℝ ∞ ψ_inv (sphereLocalInv4D θ₀ θ.1) ∧
    ψ (sphereLocalCoord4D θ) = sphereLocalInv4D θ₀ θ.1 ∧
    (ψ_inv ∘ ψ) =ᶠ[𝓝 (sphereLocalCoord4D θ)] id ∧
    (fun u => sphereLocalParam4D θ₀ (ψ u)) =ᶠ[𝓝 (sphereLocalCoord4D θ)] sphereLocalParam4D θ := by
  intro ψ ψ_inv
  have hval : sphereLocalParam4D θ (sphereLocalCoord4D θ) = θ.1 := sphereLocalParam4D_apply_coord θ
  have hθ_hemi : if 0 ≤ θ₀.1 2 then -1 < θ.1 2 else θ.1 2 < 1 := by
    split_ifs at hhemi ⊢ <;> linarith
  have hθ_self : if 0 ≤ θ.1 2 then -1 < θ.1 2 else θ.1 2 < 1 := by
    split_ifs with h <;> linarith
  have hψ_at : ψ (sphereLocalCoord4D θ) = sphereLocalInv4D θ₀ θ.1 := by
    dsimp only [ψ]; rw [hval]
  have hparam_inv : sphereLocalParam4D θ₀ (sphereLocalInv4D θ₀ θ.1) = θ.1 :=
    sphereLocalParam4D_sphereLocalInv4D θ₀ θ.2 (by split_ifs at hθ_hemi ⊢ <;> linarith)
  have hψ_cd : ContDiffAt ℝ ∞ ψ (sphereLocalCoord4D θ) :=
    (contDiffAt_sphereLocalInv4D_of_mem (hval.symm ▸ hθ_hemi)).comp (sphereLocalCoord4D θ)
      (contDiff_sphereLocalParam4D θ).contDiffAt
  have hψinv_cd : ContDiffAt ℝ ∞ ψ_inv (sphereLocalInv4D θ₀ θ.1) :=
    (contDiffAt_sphereLocalInv4D_of_mem (hparam_inv.symm ▸ hθ_self)).comp (sphereLocalInv4D θ₀ θ.1)
      (contDiff_sphereLocalParam4D θ₀).contDiffAt
  have hopen1 : IsOpen {u : Euc 2 | if 0 ≤ θ₀.1 2 then -1 < (sphereLocalParam4D θ u) 2
      else (sphereLocalParam4D θ u) 2 < 1} := by
    split_ifs
    · exact isOpen_Ioi.preimage ((PiLp.continuous_apply 2 _ 2).comp (contDiff_sphereLocalParam4D θ).continuous)
    · exact isOpen_Iio.preimage ((PiLp.continuous_apply 2 _ 2).comp (contDiff_sphereLocalParam4D θ).continuous)
  have hopen2 : IsOpen {u : Euc 2 | if 0 ≤ θ.1 2 then -1 < (sphereLocalParam4D θ u) 2
      else (sphereLocalParam4D θ u) 2 < 1} := by
    split_ifs
    · exact isOpen_Ioi.preimage ((PiLp.continuous_apply 2 _ 2).comp (contDiff_sphereLocalParam4D θ).continuous)
    · exact isOpen_Iio.preimage ((PiLp.continuous_apply 2 _ 2).comp (contDiff_sphereLocalParam4D θ).continuous)
  have hev_param : (fun u => sphereLocalParam4D θ₀ (ψ u)) =ᶠ[𝓝 (sphereLocalCoord4D θ)] sphereLocalParam4D θ := by
    filter_upwards [hopen1.mem_nhds (by change (if 0 ≤ θ₀.1 2 then _ else _); rwa [hval])] with u hu
    exact sphereLocalParam4D_sphereLocalInv4D θ₀ (sphereLocalParam4D_mem_sphere θ u)
      (by split_ifs at hu ⊢ <;> linarith)
  have hev_id : (ψ_inv ∘ ψ) =ᶠ[𝓝 (sphereLocalCoord4D θ)] id := by
    filter_upwards [hev_param, hopen2.mem_nhds (by change (if 0 ≤ θ.1 2 then _ else _); rwa [hval])] with u hu1 _
    change sphereLocalInv4D θ (sphereLocalParam4D θ₀ (ψ u)) = u
    rw [hu1]
    unfold sphereLocalInv4D sphereLocalParam4D
    split_ifs with h
    · exact sphereUPlus_sphereS2HemispherePlus u
    · exact sphereUMinus_sphereS2HemisphereMinusOriented u
  exact ⟨hψ_cd, hψinv_cd, hψ_at, hev_id, hev_param⟩

/-- **Uniform Openness of `IsRegular` Under Small Normal Pushoffs**:
If `g : AnnularCInfFramedSphere M K` is regular everywhere on `S²`, there exists `ρ_reg > 0`
such that EVERY `g.shiftFrameStep2 v₀ r₀` with `‖v₀‖ < ρ_reg` is also `IsRegular`! -/
theorem AnnularCInfFramedSphere.exists_small_shiftFrame_isRegularStep2 {K : Set M}
    (g : AnnularCInfFramedSphere M K) (hg : g.IsRegular) :
    ∃ ρ_reg : ℝ, 0 < ρ_reg ∧
      ∀ (v₀ : Euc 2) (r₀ : ℝ) (hr₀ : 0 < r₀) (hball : ‖v₀‖ + r₀ ≤ 1),
        ‖v₀‖ < ρ_reg → (g.shiftFrameStep2 v₀ r₀ hr₀ hball).IsRegular := by
  classical
  have hloc : ∀ θ₀ : SphereS2, ∃ (U : Set SphereS2) (r : ℝ),
      IsOpen U ∧ θ₀ ∈ U ∧ 0 < r ∧
      ∀ θ ∈ U, ∀ (v₀ : Euc 2) (r₀ : ℝ) (hr₀ : 0 < r₀) (hball : ‖v₀‖ + r₀ ≤ 1),
        ‖v₀‖ < r →
        Function.Bijective
          (fderiv ℝ (chartAt Euc4 ((g.shiftFrameStep2 v₀ r₀ hr₀ hball).core θ) ∘
              annularLocalFramedMap4D (g.shiftFrameStep2 v₀ r₀ hr₀ hball) θ)
            (euc2ProdToEuc4 (sphereLocalCoord4D θ, (0 : Euc 2)))) := by
    intro θ₀
    let e₀ := chartAt Euc4 (g.core θ₀)
    have he₀ : e₀ ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ M :=
      IsManifold.chart_mem_maximalAtlas (g.core θ₀)
    let F₀ : Euc4 → M := annularLocalFramedMap4D g θ₀
    have hF₀_sm : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F₀ :=
      contMDiff_annularLocalFramedMap4D g θ₀
    let z₀ : Euc4 := euc2ProdToEuc4 (sphereLocalCoord4D θ₀, (0 : Euc 2))
    have hF₀_z₀ : F₀ z₀ = g.core θ₀ := by
      simp only [F₀, z₀, annularLocalFramedMap4D, euc4ToEuc2Prod_euc2ProdToEuc4]
      exact annularLocalCoreMap4D_apply_coord g θ₀
    have hopen_src : IsOpen (F₀ ⁻¹' e₀.source) := e₀.open_source.preimage hF₀_sm.continuous
    have hz₀_src : z₀ ∈ F₀ ⁻¹' e₀.source := by rw [mem_preimage, hF₀_z₀]; exact mem_chart_source Euc4 _
    have hcd_on : ContDiffOn ℝ ∞ (e₀ ∘ F₀) (F₀ ⁻¹' e₀.source) :=
      contMDiffOn_iff_contDiffOn.mp <|
        (contMDiffOn_of_mem_maximalAtlas he₀).comp hF₀_sm.contMDiffOn (fun _ hz => hz)
    have hcont_det : ContinuousAt (fun z => LinearMap.det (fderiv ℝ (e₀ ∘ F₀) z).toLinearMap) z₀ := by
      have hfd_cont : ContinuousAt (fderiv ℝ (e₀ ∘ F₀)) z₀ :=
        (hcd_on.contDiffAt (hopen_src.mem_nhds hz₀_src)).continuousAt_fderiv (by simp)
      have hmat : Continuous (fun L : Euc4 →L[ℝ] Euc4 => LinearMap.det L.toLinearMap) := by
        let b := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
        have heq : (fun L : Euc4 →L[ℝ] Euc4 => LinearMap.det L.toLinearMap) =
            fun L => Matrix.det (LinearMap.toMatrix b b L.toLinearMap) := by
          funext L; exact (LinearMap.det_toMatrix b L.toLinearMap).symm
        rw [heq]
        refine Continuous.matrix_det ?_
        refine continuous_pi fun i => continuous_pi fun j => ?_
        have hcomp : (fun L : Euc4 →L[ℝ] Euc4 => LinearMap.toMatrix b b L.toLinearMap i j) =
            fun L => (L (EuclideanSpace.single j (1 : ℝ))) i := by
          funext L; exact toMatrix_basisFun_apply_step2 L.toLinearMap i j
        rw [hcomp]
        exact (PiLp.continuous_apply 2 _ i).comp
          (ContinuousLinearMap.apply ℝ Euc4 (EuclideanSpace.single j (1 : ℝ))).continuous
      exact hmat.continuousAt.comp hfd_cont
    have hdet_ne : LinearMap.det (fderiv ℝ (e₀ ∘ F₀) z₀).toLinearMap ≠ 0 :=
      det_ne_zero_of_bijective_step2 (hg θ₀)
    have hopen_det : {z : Euc4 | z ∈ F₀ ⁻¹' e₀.source ∧
        LinearMap.det (fderiv ℝ (e₀ ∘ F₀) z).toLinearMap ≠ 0} ∈ 𝓝 z₀ :=
      Filter.inter_mem (hopen_src.mem_nhds hz₀_src) (hcont_det.preimage_mem_nhds (isOpen_ne.mem_nhds hdet_ne))
    obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.mem_nhds_iff.mp hopen_det
    let H0 : Set SphereS2 :=
      {θ : SphereS2 | if 0 ≤ θ₀.1 2 then -1 / 2 < θ.1 2 else θ.1 2 < 1 / 2}
    have hH0_open : IsOpen H0 := by
      dsimp only [H0]; split_ifs
      · exact isOpen_Ioi.preimage ((PiLp.continuous_apply 2 _ 2).comp continuous_subtype_val)
      · exact isOpen_Iio.preimage ((PiLp.continuous_apply 2 _ 2).comp continuous_subtype_val)
    have hθ₀_H0 : θ₀ ∈ H0 := by
      change (if 0 ≤ θ₀.1 2 then -1 / 2 < θ₀.1 2 else θ₀.1 2 < 1 / 2)
      split_ifs <;> linarith
    have hinv_contOn : ContinuousOn (fun θ : SphereS2 => sphereLocalInv4D θ₀ θ.1) H0 := fun θ hθ =>
      ((contDiffAt_sphereLocalInv4D_of_mem (by
        change (if 0 ≤ θ₀.1 2 then -1 / 2 < θ.1 2 else θ.1 2 < 1 / 2) at hθ
        split_ifs at hθ ⊢ <;> linarith)).continuousAt.comp
        continuous_subtype_val.continuousAt).continuousWithinAt
    let U : Set SphereS2 := H0 ∩ (fun θ : SphereS2 => sphereLocalInv4D θ₀ θ.1) ⁻¹'
      Metric.ball (sphereLocalCoord4D θ₀) (δ / 2)
    have hU_open : IsOpen U := hinv_contOn.isOpen_inter_preimage hH0_open Metric.isOpen_ball
    have hθ₀_U : θ₀ ∈ U := ⟨hθ₀_H0, by
      rw [mem_preimage, sphereLocalInv4D_self]; exact Metric.mem_ball_self (half_pos hδ_pos)⟩
    refine ⟨U, δ / 2, hU_open, hθ₀_U, half_pos hδ_pos, fun θ hθ v₀ r₀ hr₀ hball hv₀ => ?_⟩
    let u₁ : Euc 2 := sphereLocalInv4D θ₀ θ.1
    let z₁ : Euc4 := euc2ProdToEuc4 (u₁, v₀)
    have hz₁_ball : z₁ ∈ Metric.ball z₀ δ := by
      rw [Metric.mem_ball, dist_eq_norm]
      have hsub : z₁ - z₀ = euc2ProdToEuc4 (u₁ - sphereLocalCoord4D θ₀, v₀) := by
        ext i; fin_cases i <;> simp [z₁, z₀, euc2ProdToEuc4]
      rw [hsub]
      have hnorm : ‖euc2ProdToEuc4 (u₁ - sphereLocalCoord4D θ₀, v₀)‖ ≤
          ‖u₁ - sphereLocalCoord4D θ₀‖ + ‖v₀‖ := by
        have hsq : ‖euc2ProdToEuc4 (u₁ - sphereLocalCoord4D θ₀, v₀)‖ ^ 2 =
            ‖u₁ - sphereLocalCoord4D θ₀‖ ^ 2 + ‖v₀‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
            Fin.sum_univ_four, Fin.sum_univ_two, Fin.sum_univ_two]
          simp [euc2ProdToEuc4]; ring
        nlinarith [norm_nonneg (euc2ProdToEuc4 (u₁ - sphereLocalCoord4D θ₀, v₀)),
          norm_nonneg (u₁ - sphereLocalCoord4D θ₀), norm_nonneg v₀]
      have hu₁_lt : ‖u₁ - sphereLocalCoord4D θ₀‖ < δ / 2 := by
        rw [← dist_eq_norm]; exact Metric.mem_ball.mp hθ.2
      linarith
    have hz₁_ok := hδ_sub hz₁_ball
    have hF₀_z₁_src : F₀ z₁ ∈ e₀.source := hz₁_ok.1
    have hdet_z₁_ne : LinearMap.det (fderiv ℝ (e₀ ∘ F₀) z₁).toLinearMap ≠ 0 := hz₁_ok.2
    have hF₀_z₁_bij : Function.Bijective (fderiv ℝ (e₀ ∘ F₀) z₁) :=
      bijective_of_det_ne_zero_step2 hdet_z₁_ne
    have hF₀_z₁_eq : F₀ z₁ = (g.shiftFrameStep2 v₀ r₀ hr₀ hball).core θ := by
      have hparam : sphereLocalParam4D θ₀ u₁ = θ.1 :=
        sphereLocalParam4D_sphereLocalInv4D θ₀ θ.2 (by
          have h : if 0 ≤ θ₀.1 2 then -1 / 2 < θ.1 2 else θ.1 2 < 1 / 2 := hθ.1
          split_ifs at h ⊢ <;> linarith)
      simp only [F₀, z₁, annularLocalFramedMap4D, euc4ToEuc2Prod_euc2ProdToEuc4, hparam]
      rw [g.shiftFrame_core_eq_parallelPushoffStep2]
      exact g.extMap_eq θ ⟨v₀, mem_closedBall_zero_iff.mpr (by linarith)⟩
    -- Build source reparametrization `Φ_src : Euc4 → Euc4` near `z_θ` sending `z_θ ↦ z₁`:
    obtain ⟨hψ_cd, hψinv_cd, hψ_at, hev_id, hev_param⟩ :=
      sphereLocalInv4D_sphereLocalParam4D_near (θ₀ := θ₀) (θ := θ) hθ.1
    let z_θ : Euc4 := euc2ProdToEuc4 (sphereLocalCoord4D θ, (0 : Euc 2))
    let Φ_src : Euc4 → Euc4 := fun z =>
      euc2ProdToEuc4 (sphereLocalInv4D θ₀ (sphereLocalParam4D θ (euc4ToEuc2Prod z).1),
        v₀ + r₀ • (euc4ToEuc2Prod z).2)
    let Φ_inv : Euc4 → Euc4 := fun z =>
      euc2ProdToEuc4 (sphereLocalInv4D θ (sphereLocalParam4D θ₀ (euc4ToEuc2Prod z).1),
        r₀⁻¹ • ((euc4ToEuc2Prod z).2 - v₀))
    have hΦ_pt : Φ_src z_θ = z₁ := by
      simp only [Φ_src, z_θ, z₁, u₁, euc4ToEuc2Prod_euc2ProdToEuc4, smul_zero, add_zero, hψ_at]
    have hfst_cd : ContDiff ℝ ∞ (fun z : Euc4 => (euc4ToEuc2Prod z).1) :=
      contDiff_fst.comp euc4ProdCLEStep2.contDiff
    have hsnd_cd : ContDiff ℝ ∞ (fun z : Euc4 => (euc4ToEuc2Prod z).2) :=
      contDiff_snd.comp euc4ProdCLEStep2.contDiff
    have hz_θ_fst : (euc4ToEuc2Prod z_θ).1 = sphereLocalCoord4D θ := by
      simp [z_θ, euc4ToEuc2Prod_euc2ProdToEuc4]
    have hz₁_fst : (euc4ToEuc2Prod z₁).1 = sphereLocalInv4D θ₀ θ.1 := by
      simp [z₁, u₁, euc4ToEuc2Prod_euc2ProdToEuc4]
    have hψ_at_z : ContDiffAt ℝ ∞
        (fun z : Euc4 => sphereLocalInv4D θ₀ (sphereLocalParam4D θ (euc4ToEuc2Prod z).1)) z_θ := by
      have h1 : ContDiffAt ℝ ∞ (fun u : Euc 2 => sphereLocalInv4D θ₀ (sphereLocalParam4D θ u))
          ((fun z : Euc4 => (euc4ToEuc2Prod z).1) z_θ) := by
        dsimp only; rw [hz_θ_fst]; exact hψ_cd
      exact h1.comp z_θ (hfst_cd.contDiffAt (x := z_θ))
    have hψinv_at_z : ContDiffAt ℝ ∞
        (fun z : Euc4 => sphereLocalInv4D θ (sphereLocalParam4D θ₀ (euc4ToEuc2Prod z).1)) z₁ := by
      have h1 : ContDiffAt ℝ ∞ (fun u : Euc 2 => sphereLocalInv4D θ (sphereLocalParam4D θ₀ u))
          ((fun z : Euc4 => (euc4ToEuc2Prod z).1) z₁) := by
        dsimp only; rw [hz₁_fst]; exact hψinv_cd
      exact h1.comp z₁ (hfst_cd.contDiffAt (x := z₁))
    have hΦ_cd : ContDiffAt ℝ ∞ Φ_src z_θ :=
      euc4ProdCLEStep2.symm.contDiff.contDiffAt.comp z_θ
        (hψ_at_z.prodMk (contDiffAt_const.add (hsnd_cd.contDiffAt.const_smul r₀)))
    have hΦinv_cd : ContDiffAt ℝ ∞ Φ_inv z₁ :=
      euc4ProdCLEStep2.symm.contDiff.contDiffAt.comp z₁
        (hψinv_at_z.prodMk ((hsnd_cd.contDiffAt.sub contDiffAt_const).const_smul r₀⁻¹))
    have ht_fst_zθ : Filter.Tendsto (fun z : Euc4 => (euc4ToEuc2Prod z).1)
        (𝓝 z_θ) (𝓝 (sphereLocalCoord4D θ)) := by
      rw [← hz_θ_fst]; exact hfst_cd.continuous.continuousAt
    have hΦ_left : (Φ_inv ∘ Φ_src) =ᶠ[𝓝 z_θ] id := by
      have hev' := hev_id.comp_tendsto ht_fst_zθ
      filter_upwards [hev'] with z hz
      change euc2ProdToEuc4 (sphereLocalInv4D θ (sphereLocalParam4D θ₀
          (sphereLocalInv4D θ₀ (sphereLocalParam4D θ (euc4ToEuc2Prod z).1))),
          r₀⁻¹ • (v₀ + r₀ • (euc4ToEuc2Prod z).2 - v₀)) = z
      have hz1 : sphereLocalInv4D θ (sphereLocalParam4D θ₀
          (sphereLocalInv4D θ₀ (sphereLocalParam4D θ (euc4ToEuc2Prod z).1))) = (euc4ToEuc2Prod z).1 := hz
      rw [hz1, add_sub_cancel_left, inv_smul_smul₀ hr₀.ne', Prod.mk.eta, euc2ProdToEuc4_euc4ToEuc2Prod]
    have hΦ_bij : Function.Bijective (fderiv ℝ Φ_src z_θ) := by
      have hcomp := fderiv_comp z_θ
        (by rw [hΦ_pt]; exact hΦinv_cd.differentiableAt (by simp))
        (hΦ_cd.differentiableAt (by simp))
      have hid : fderiv ℝ (Φ_inv ∘ Φ_src) z_θ = ContinuousLinearMap.id ℝ Euc4 := by
        rw [hΦ_left.fderiv_eq, (hasFDerivAt_id z_θ).fderiv]
      have hinj : Function.Injective (fderiv ℝ Φ_src z_θ) := fun a b hEq => by
        have h1 := congrArg (fderiv ℝ Φ_inv (Φ_src z_θ)) hEq
        change ((fderiv ℝ Φ_inv (Φ_src z_θ)).comp (fderiv ℝ Φ_src z_θ)) a =
          ((fderiv ℝ Φ_inv (Φ_src z_θ)).comp (fderiv ℝ Φ_src z_θ)) b at h1
        rw [← hcomp, hid] at h1; exact h1
      exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
    -- Compare `chartAt p ∘ annularLocalFramedMap4D g_s θ` with `(chartAt p ∘ e₀.symm) ∘ (e₀ ∘ F₀) ∘ Φ_src`:
    let p : M := (g.shiftFrameStep2 v₀ r₀ hr₀ hball).core θ
    let e_p := chartAt Euc4 p
    have he_p : e_p ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ M :=
      IsManifold.chart_mem_maximalAtlas p
    have hp_src0 : p ∈ e₀.source := by dsimp only [p]; rwa [← hF₀_z₁_eq]
    have hp_srcp : p ∈ e_p.source := mem_chart_source Euc4 p
    have hev_map : (e_p ∘ annularLocalFramedMap4D (g.shiftFrameStep2 v₀ r₀ hr₀ hball) θ) =ᶠ[𝓝 z_θ]
        ((e_p ∘ e₀.symm) ∘ ((e₀ ∘ F₀) ∘ Φ_src)) := by
      have hev1 := hev_param.comp_tendsto ht_fst_zθ
      have hev2 : ∀ᶠ z in 𝓝 z_θ, F₀ (Φ_src z) ∈ e₀.source :=
        (hF₀_sm.continuous.continuousAt.comp hΦ_cd.continuousAt).eventually
          (by dsimp only [Function.comp_apply]; rw [hΦ_pt]; exact e₀.open_source.mem_nhds hF₀_z₁_src)
      filter_upwards [hev1, hev2] with z hz1 hz2
      change e_p (g.extMap (sphereLocalParam4D θ (euc4ToEuc2Prod z).1, v₀ + r₀ • (euc4ToEuc2Prod z).2)) =
        e_p (e₀.symm (e₀ (F₀ (Φ_src z))))
      rw [e₀.left_inv hz2]
      dsimp only [F₀, Φ_src, annularLocalFramedMap4D]
      rw [euc4ToEuc2Prod_euc2ProdToEuc4]
      exact congrArg (fun w => e_p (g.extMap (w, v₀ + r₀ • (euc4ToEuc2Prod z).2))) hz1.symm
    have hτ_cd : ContDiffAt ℝ ∞ (e_p ∘ e₀.symm) (e₀ p) :=
      contMDiffAt_iff_contDiffAt.mp <|
        ((contMDiffOn_of_mem_maximalAtlas he_p).contMDiffAt (e_p.open_source.mem_nhds
          (by rw [e₀.left_inv hp_src0]; exact hp_srcp))).comp (e₀ p)
          ((contMDiffOn_symm_of_mem_maximalAtlas he₀).contMDiffAt
            (e₀.open_target.mem_nhds (e₀.map_source hp_src0)))
    have hτ_bij := chartTransition_bijective_fderiv e₀ e_p he₀ he_p hp_src0 hp_srcp
    have hF₀_cd : ContDiffAt ℝ ∞ (e₀ ∘ F₀) z₁ := hcd_on.contDiffAt (hopen_src.mem_nhds hF₀_z₁_src)
    have hfd_inner : fderiv ℝ ((e₀ ∘ F₀) ∘ Φ_src) z_θ =
        (fderiv ℝ (e₀ ∘ F₀) z₁).comp (fderiv ℝ Φ_src z_θ) := by
      have h := fderiv_comp z_θ (by rw [hΦ_pt]; exact hF₀_cd.differentiableAt (by simp))
        (hΦ_cd.differentiableAt (by simp))
      rwa [hΦ_pt] at h
    have hfd_tot : fderiv ℝ (e_p ∘ annularLocalFramedMap4D (g.shiftFrameStep2 v₀ r₀ hr₀ hball) θ) z_θ =
        (fderiv ℝ (e_p ∘ e₀.symm) (e₀ p)).comp ((fderiv ℝ (e₀ ∘ F₀) z₁).comp (fderiv ℝ Φ_src z_θ)) := by
      rw [hev_map.fderiv_eq]
      have hF₀_diff_at : DifferentiableAt ℝ (e₀ ∘ F₀) (Φ_src z_θ) := by
        rw [hΦ_pt]; exact hF₀_cd.differentiableAt (by simp)
      have hdiff_in : DifferentiableAt ℝ ((e₀ ∘ F₀) ∘ Φ_src) z_θ :=
        hF₀_diff_at.comp z_θ (hΦ_cd.differentiableAt (by simp))
      have hval_in : ((e₀ ∘ F₀) ∘ Φ_src) z_θ = e₀ p := by
        change e₀ (F₀ (Φ_src z_θ)) = e₀ p; rw [hΦ_pt, hF₀_z₁_eq]
      have h := fderiv_comp z_θ (by rw [hval_in]; exact hτ_cd.differentiableAt (by simp)) hdiff_in
      rw [hval_in, hfd_inner] at h
      exact h
    change Function.Bijective (fderiv ℝ (e_p ∘ annularLocalFramedMap4D (g.shiftFrameStep2 v₀ r₀ hr₀ hball) θ) z_θ)
    rw [hfd_tot]
    exact hτ_bij.comp (hF₀_z₁_bij.comp hΦ_bij)
  choose U r hU hθU hr hspec using hloc
  obtain ⟨s, hs_cov⟩ := isCompact_univ.elim_finite_subcover U hU (fun θ _ => mem_iUnion.mpr ⟨θ, hθU θ⟩)
  let ρ_reg : ℝ := if hs : s.Nonempty then s.inf' hs r else 1
  have hρ_pos : 0 < ρ_reg := by
    dsimp only [ρ_reg]; split_ifs with hs
    · exact (Finset.lt_inf'_iff hs).mpr fun θ _ => hr θ
    · exact one_pos
  refine ⟨ρ_reg, hρ_pos, fun v₀ r₀ hr₀ hball hv₀ θ => ?_⟩
  rcases mem_iUnion₂.mp (hs_cov (mem_univ θ)) with ⟨c, hcs, hθc⟩
  have hle : ρ_reg ≤ r c := by
    dsimp only [ρ_reg]; rw [dite_eq_left ⟨c, hcs⟩]; exact Finset.inf'_le r hcs
  exact hspec c θ hθc v₀ r₀ hr₀ hball (lt_of_lt_of_le hv₀ hle)

/-- **Normal-Frame Orientation Flip (`flipNormalFrame`)**: reflects `(v₀, v₁) ↦ (-v₀, v₁)` in the
normal fiber. Preserves `core`, `annularLocalCoreMap4D`, `Set.range framing`, `inj`, `IsRegular`,
and `annularSphereAlgInter` **IDENTICALLY**, while negating the 4D framing Jacobian determinant! -/
def AnnularCInfFramedSphere.flipNormalFrame {K : Set M}
    (g : AnnularCInfFramedSphere M K) : AnnularCInfFramedSphere M K :=
  let hmem : ∀ v : ClosedD2, reflectX0Euc2CLEStep2 v.1 ∈ ClosedD2 := fun v => by
    rw [mem_closedBall_zero_iff, reflectX0Euc2CLEStep2_norm]
    exact mem_closedBall_zero_iff.mp v.2
  let f : SphereS2 × ClosedD2 → SphereS2 × ClosedD2 := fun q => (q.1, ⟨reflectX0Euc2CLEStep2 q.2.1, hmem q.2⟩)
  have hf_cont : Continuous f := continuous_fst.prodMk
    ((reflectX0Euc2CLEStep2.continuous.comp (continuous_subtype_val.comp continuous_snd)).subtype_mk _)
  { framing := ⟨fun p => g.framing (f p), g.framing.continuous.comp hf_cont⟩
    disjoint_K := g.disjoint_K.mono_left (by rintro _ ⟨p, rfl⟩; exact ⟨f p, rfl⟩)
    locally_injective := fun p => by
      obtain ⟨U, hU_nhds, hU_inj⟩ := g.locally_injective (f p)
      refine ⟨f ⁻¹' U, hf_cont.continuousAt.preimage_mem_nhds hU_nhds, fun a ha b hb hEq => ?_⟩
      have h1 : f a = f b := hU_inj ha hb hEq
      exact Prod.ext (by simpa [f] using congrArg Prod.fst h1)
        (Subtype.ext (reflectX0Euc2CLEStep2.injective (congrArg (fun q : SphereS2 × ClosedD2 => q.2.1) h1)))
    extMap := fun p => g.extMap (p.1, reflectX0Euc2CLEStep2 p.2)
    contMDiffOn_extMap :=
      g.contMDiffOn_extMap.comp
        (contDiff_fst.prodMk (reflectX0Euc2CLEStep2.contDiff.comp contDiff_snd)).contMDiff.contMDiffOn
        (fun _ hp => ⟨hp.1, trivial⟩)
    extMap_eq := fun w v => g.extMap_eq w ⟨reflectX0Euc2CLEStep2 v.1, hmem v⟩ }

@[simp] lemma AnnularCInfFramedSphere.flipNormalFrame_core {K : Set M}
    (g : AnnularCInfFramedSphere M K) : g.flipNormalFrame.core = g.core := by
  apply ContinuousMap.ext; intro w
  change g.framing (w, ⟨reflectX0Euc2CLEStep2 0, _⟩) = g.framing (w, ⟨0, _⟩)
  congr 2; apply Subtype.ext; simp

lemma AnnularCInfFramedSphere.flipNormalFrame_localCoreMap {K : Set M}
    (g : AnnularCInfFramedSphere M K) (θ : SphereS2) :
    annularLocalCoreMap4D g.flipNormalFrame θ = annularLocalCoreMap4D g θ := by
  funext u; simp [annularLocalCoreMap4D, AnnularCInfFramedSphere.flipNormalFrame]

lemma AnnularCInfFramedSphere.flipNormalFrame_range_framing {K : Set M}
    (g : AnnularCInfFramedSphere M K) :
    Set.range g.flipNormalFrame.framing = Set.range g.framing := by
  ext m; constructor
  · rintro ⟨⟨w, v⟩, rfl⟩; exact ⟨_, rfl⟩
  · rintro ⟨⟨w, v⟩, rfl⟩
    refine ⟨(w, ⟨reflectX0Euc2CLEStep2 v.1, by
      rw [mem_closedBall_zero_iff, reflectX0Euc2CLEStep2_norm]
      exact mem_closedBall_zero_iff.mp v.2⟩), ?_⟩
    change g.framing (w, ⟨reflectX0Euc2CLEStep2 (reflectX0Euc2CLEStep2 v.1), _⟩) = g.framing (w, v)
    congr 2; apply Subtype.ext; exact reflectX0Euc2CLEStep2.left_inv v.1

lemma AnnularCInfFramedSphere.flipNormalFrame_framing_inj {K : Set M}
    {g : AnnularCInfFramedSphere M K} (hg : Function.Injective g.framing) :
    Function.Injective g.flipNormalFrame.framing := fun a b hEq => by
  have h1 := hg hEq
  exact Prod.ext (by simpa using congrArg Prod.fst h1)
    (Subtype.ext (reflectX0Euc2CLEStep2.injective (congrArg (fun q : SphereS2 × ClosedD2 => q.2.1) h1)))

lemma AnnularCInfFramedSphere.flipNormalFrame_isRegular {K : Set M}
    {g : AnnularCInfFramedSphere M K} (hg : g.IsRegular) :
    g.flipNormalFrame.IsRegular := by
  intro θ
  have hcomp : chartAt Euc4 (g.flipNormalFrame.core θ) ∘ annularLocalFramedMap4D g.flipNormalFrame θ =
      (chartAt Euc4 (g.core θ) ∘ annularLocalFramedMap4D g θ) ∘ reflectX2Euc4CLEStep2 := by
    funext z
    rw [g.flipNormalFrame_core]
    have hR : euc4ToEuc2Prod (reflectX2Euc4CLEStep2 z) =
        ((euc4ToEuc2Prod z).1, reflectX0Euc2CLEStep2 (euc4ToEuc2Prod z).2) := by
      apply Prod.ext <;> (ext i; fin_cases i <;> simp [euc4ToEuc2Prod, reflectX2Euc4CLEStep2, reflectX0Euc2CLEStep2])
    change chartAt Euc4 (g.core θ) (g.extMap (sphereLocalParam4D θ (euc4ToEuc2Prod z).1,
        reflectX0Euc2CLEStep2 (euc4ToEuc2Prod z).2)) =
      chartAt Euc4 (g.core θ) (g.extMap (sphereLocalParam4D θ (euc4ToEuc2Prod (reflectX2Euc4CLEStep2 z)).1,
        (euc4ToEuc2Prod (reflectX2Euc4CLEStep2 z)).2))
    rw [hR]
  have hpt : reflectX2Euc4CLEStep2 (euc2ProdToEuc4 (sphereLocalCoord4D θ, (0 : Euc 2))) =
      euc2ProdToEuc4 (sphereLocalCoord4D θ, (0 : Euc 2)) := by
    ext i; fin_cases i <;> simp [reflectX2Euc4CLEStep2, euc2ProdToEuc4]
  rw [hcomp, reflectX2Euc4CLEStep2.comp_right_fderiv, hpt]
  exact (hg θ).comp reflectX2Euc4CLEStep2.bijective

/-- `SO(2)` rotation `rot2CLE α : Euc 2 ≃L[ℝ] Euc 2` of the normal fiber. -/
def rot2CLEStep2 (α : ℝ) : Euc 2 ≃L[ℝ] Euc 2 :=
  ({ toFun := fun v => WithLp.toLp 2 ![Real.cos α * v 0 - Real.sin α * v 1, Real.sin α * v 0 + Real.cos α * v 1]
     invFun := fun v => WithLp.toLp 2 ![Real.cos α * v 0 + Real.sin α * v 1, -Real.sin α * v 0 + Real.cos α * v 1]
     left_inv := fun v => by
       have hcs := Real.cos_sq_add_sin_sq α
       ext i; fin_cases i
       · change Real.cos α * (Real.cos α * v 0 - Real.sin α * v 1) +
             Real.sin α * (Real.sin α * v 0 + Real.cos α * v 1) = v 0
         linear_combination v 0 * hcs
       · change -Real.sin α * (Real.cos α * v 0 - Real.sin α * v 1) +
             Real.cos α * (Real.sin α * v 0 + Real.cos α * v 1) = v 1
         linear_combination v 1 * hcs
     right_inv := fun v => by
       have hcs := Real.cos_sq_add_sin_sq α
       ext i; fin_cases i
       · change Real.cos α * (Real.cos α * v 0 + Real.sin α * v 1) -
             Real.sin α * (-Real.sin α * v 0 + Real.cos α * v 1) = v 0
         linear_combination v 0 * hcs
       · change Real.sin α * (Real.cos α * v 0 + Real.sin α * v 1) +
             Real.cos α * (-Real.sin α * v 0 + Real.cos α * v 1) = v 1
         linear_combination v 1 * hcs
     map_add' := fun a b => by ext i; fin_cases i <;> simp <;> ring
     map_smul' := fun c a => by ext i; fin_cases i <;> simp <;> ring } :
    Euc 2 ≃ₗ[ℝ] Euc 2).toContinuousLinearEquiv

@[simp] lemma rot2CLEStep2_apply_0 (α : ℝ) (v : Euc 2) :
    (rot2CLEStep2 α v) 0 = Real.cos α * v 0 - Real.sin α * v 1 := rfl

@[simp] lemma rot2CLEStep2_apply_1 (α : ℝ) (v : Euc 2) :
    (rot2CLEStep2 α v) 1 = Real.sin α * v 0 + Real.cos α * v 1 := rfl

lemma rot2CLEStep2_norm (α : ℝ) (v : Euc 2) : ‖rot2CLEStep2 α v‖ = ‖v‖ := by
  have hcs := Real.cos_sq_add_sin_sq α
  have hsq : ‖rot2CLEStep2 α v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, sq_abs, rot2CLEStep2_apply_0, rot2CLEStep2_apply_1]
    linear_combination (v 0 ^ 2 + v 1 ^ 2) * hcs
  nlinarith [norm_nonneg (rot2CLEStep2 α v), norm_nonneg v]

/-- Rotate the normal framing fiber by `rot2CLEStep2 α` (leaves `core` identically unchanged). -/
def AnnularCInfFramedSphere.rotNormalFrame {K : Set M}
    (g : AnnularCInfFramedSphere M K) (α : ℝ) : AnnularCInfFramedSphere M K :=
  let hmem : ∀ v : ClosedD2, rot2CLEStep2 α v.1 ∈ ClosedD2 := fun v => by
    rw [mem_closedBall_zero_iff, rot2CLEStep2_norm]
    exact mem_closedBall_zero_iff.mp v.2
  let f : SphereS2 × ClosedD2 → SphereS2 × ClosedD2 := fun q => (q.1, ⟨rot2CLEStep2 α q.2.1, hmem q.2⟩)
  have hf_cont : Continuous f := continuous_fst.prodMk
    ((rot2CLEStep2 α |>.continuous.comp (continuous_subtype_val.comp continuous_snd)).subtype_mk _)
  { framing := ⟨fun p => g.framing (f p), g.framing.continuous.comp hf_cont⟩
    disjoint_K := g.disjoint_K.mono_left (by rintro _ ⟨p, rfl⟩; exact ⟨f p, rfl⟩)
    locally_injective := fun p => by
      obtain ⟨U, hU_nhds, hU_inj⟩ := g.locally_injective (f p)
      refine ⟨f ⁻¹' U, hf_cont.continuousAt.preimage_mem_nhds hU_nhds, fun a ha b hb hEq => ?_⟩
      have h1 : f a = f b := hU_inj ha hb hEq
      exact Prod.ext (by simpa [f] using congrArg Prod.fst h1)
        (Subtype.ext ((rot2CLEStep2 α).injective (congrArg (fun q : SphereS2 × ClosedD2 => q.2.1) h1)))
    extMap := fun p => g.extMap (p.1, rot2CLEStep2 α p.2)
    contMDiffOn_extMap :=
      g.contMDiffOn_extMap.comp
        (contDiff_fst.prodMk ((rot2CLEStep2 α).contDiff.comp contDiff_snd)).contMDiff.contMDiffOn
        (fun _ hp => ⟨hp.1, trivial⟩)
    extMap_eq := fun w v => g.extMap_eq w ⟨rot2CLEStep2 α v.1, hmem v⟩ }

@[simp] lemma AnnularCInfFramedSphere.rotNormalFrame_core {K : Set M}
    (g : AnnularCInfFramedSphere M K) (α : ℝ) : (g.rotNormalFrame α).core = g.core := by
  apply ContinuousMap.ext; intro w
  change g.framing (w, ⟨rot2CLEStep2 α 0, _⟩) = g.framing (w, ⟨0, _⟩)
  congr 2; apply Subtype.ext; simp

lemma AnnularCInfFramedSphere.rotNormalFrame_localCoreMap {K : Set M}
    (g : AnnularCInfFramedSphere M K) (α : ℝ) (θ : SphereS2) :
    annularLocalCoreMap4D (g.rotNormalFrame α) θ = annularLocalCoreMap4D g θ := by
  funext u; simp [annularLocalCoreMap4D, AnnularCInfFramedSphere.rotNormalFrame]

lemma AnnularCInfFramedSphere.rotNormalFrame_range_framing {K : Set M}
    (g : AnnularCInfFramedSphere M K) (α : ℝ) :
    Set.range (g.rotNormalFrame α).framing = Set.range g.framing := by
  ext m; constructor
  · rintro ⟨⟨w, v⟩, rfl⟩; exact ⟨_, rfl⟩
  · rintro ⟨⟨w, v⟩, rfl⟩
    refine ⟨(w, ⟨(rot2CLEStep2 α).symm v.1, by
      have h := rot2CLEStep2_norm α ((rot2CLEStep2 α).symm v.1)
      rw [(rot2CLEStep2 α).apply_symm_apply] at h
      rw [mem_closedBall_zero_iff, ← h]
      exact mem_closedBall_zero_iff.mp v.2⟩), ?_⟩
    change g.framing (w, ⟨rot2CLEStep2 α ((rot2CLEStep2 α).symm v.1), _⟩) = g.framing (w, v)
    congr 2; apply Subtype.ext; exact (rot2CLEStep2 α).apply_symm_apply v.1

lemma AnnularCInfFramedSphere.rotNormalFrame_framing_inj {K : Set M}
    {g : AnnularCInfFramedSphere M K} (hg : Function.Injective g.framing) (α : ℝ) :
    Function.Injective (g.rotNormalFrame α).framing := fun a b hEq => by
  have h1 := hg hEq
  exact Prod.ext (by simpa using congrArg Prod.fst h1)
    (Subtype.ext ((rot2CLEStep2 α).injective (congrArg (fun q : SphereS2 × ClosedD2 => q.2.1) h1)))

lemma AnnularCInfFramedSphere.rotNormalFrame_isRegular {K : Set M}
    {g : AnnularCInfFramedSphere M K} (hg : g.IsRegular) (α : ℝ) :
    (g.rotNormalFrame α).IsRegular := by
  intro θ
  let R4 : Euc4 ≃L[ℝ] Euc4 :=
    euc4ProdCLEStep2.trans
      (((ContinuousLinearEquiv.refl ℝ (Euc 2)).prodCongr (rot2CLEStep2 α)).trans euc4ProdCLEStep2.symm)
  have hcomp : chartAt Euc4 ((g.rotNormalFrame α).core θ) ∘ annularLocalFramedMap4D (g.rotNormalFrame α) θ =
      (chartAt Euc4 (g.core θ) ∘ annularLocalFramedMap4D g θ) ∘ R4 := by
    funext z
    rw [g.rotNormalFrame_core]
    have hR4 : euc4ToEuc2Prod (R4 z) = ((euc4ToEuc2Prod z).1, rot2CLEStep2 α (euc4ToEuc2Prod z).2) := by
      change euc4ProdCLEStep2 (R4 z) = _; simp [R4, euc4ProdCLEStep2]
    change chartAt Euc4 (g.core θ)
        (g.extMap (sphereLocalParam4D θ (euc4ToEuc2Prod z).1, rot2CLEStep2 α (euc4ToEuc2Prod z).2)) =
      chartAt Euc4 (g.core θ)
        (g.extMap (sphereLocalParam4D θ (euc4ToEuc2Prod (R4 z)).1, (euc4ToEuc2Prod (R4 z)).2))
    rw [hR4]
  have hpt : R4 (euc2ProdToEuc4 (sphereLocalCoord4D θ, (0 : Euc 2))) =
      euc2ProdToEuc4 (sphereLocalCoord4D θ, (0 : Euc 2)) := by
    apply euc4ProdCLEStep2.injective
    simp [R4, euc4ProdCLEStep2, euc4ToEuc2Prod_euc2ProdToEuc4]
  rw [hcomp, R4.comp_right_fderiv, hpt]
  exact (hg θ).comp R4.bijective

end AnnularFrameOps

/-! ## Part 3 — Orientation-Preserving `S²` Diffeomorphisms (`rotZS2`, `rotYS2`, `mobiusZS2`, `mobiusShiftS2`) -/

section OrientationPreservingS2

/-- An orientation-preserving `C^∞` self-diffeomorphism of `SphereS2` extended smoothly to `Euc 3 \ {0}`. -/
structure OrientationPreservingS2Diffeo where
  toHomeo : SphereS2 ≃ₜ SphereS2
  extFun : Euc 3 → Euc 3
  extInv : Euc 3 → Euc 3
  contDiffOn_extFun : ContDiffOn ℝ ∞ extFun {x : Euc 3 | x ≠ 0}
  contDiffOn_extInv : ContDiffOn ℝ ∞ extInv {x : Euc 3 | x ≠ 0}
  maps_ne_zero : ∀ x : Euc 3, x ≠ 0 → extFun x ≠ 0
  inv_maps_ne_zero : ∀ x : Euc 3, x ≠ 0 → extInv x ≠ 0
  extFun_eq : ∀ w : SphereS2, extFun w.1 = (toHomeo w).1
  extInv_eq : ∀ w : SphereS2, extInv w.1 = (toHomeo.symm w).1
  det_pos : ∀ w : SphereS2,
    0 < LinearMap.det (fderiv ℝ (fun u : Euc 2 =>
      sphereLocalInv4D (toHomeo w) (extFun (sphereLocalParam4D w u)))
        (sphereLocalCoord4D w)).toLinearMap

/-- Reparametrize an `AnnularCInfFramedSphere` along an orientation-preserving `S²` diffeomorphism. -/
def AnnularCInfFramedSphere.reparamS2Step2 {K : Set M}
    (g : AnnularCInfFramedSphere M K) (φ : OrientationPreservingS2Diffeo) :
    AnnularCInfFramedSphere M K where
  framing := ⟨fun p => g.framing (φ.toHomeo p.1, p.2),
    g.framing.continuous.comp ((φ.toHomeo.continuous.comp continuous_fst).prodMk continuous_snd)⟩
  disjoint_K := g.disjoint_K.mono_left (by rintro _ ⟨⟨w, v⟩, rfl⟩; exact ⟨(φ.toHomeo w, v), rfl⟩)
  locally_injective := fun p => by
    obtain ⟨U, hU, hU_inj⟩ := g.locally_injective (φ.toHomeo p.1, p.2)
    let f : SphereS2 × ClosedD2 → SphereS2 × ClosedD2 := fun q => (φ.toHomeo q.1, q.2)
    have hf_cont : Continuous f := (φ.toHomeo.continuous.comp continuous_fst).prodMk continuous_snd
    refine ⟨f ⁻¹' U, hf_cont.continuousAt.preimage_mem_nhds hU, fun a ha b hb hEq => ?_⟩
    have h1 := hU_inj ha hb hEq
    exact Prod.ext (φ.toHomeo.injective (by simpa [f] using congrArg Prod.fst h1))
      (by simpa [f] using congrArg Prod.snd h1)
  extMap := fun p => g.extMap (φ.extFun p.1, p.2)
  contMDiffOn_extMap :=
    g.contMDiffOn_extMap.comp
      ((φ.contDiffOn_extFun.comp contDiffOn_fst (fun _ hp => (by exact hp.1))).prodMk contDiffOn_snd).contMDiffOn
      (fun _ hp => ⟨φ.maps_ne_zero _ hp.1, trivial⟩)
  extMap_eq := fun w v => by rw [φ.extFun_eq w]; exact g.extMap_eq (φ.toHomeo w) v

@[simp] lemma AnnularCInfFramedSphere.reparamS2_coreStep2 {K : Set M}
    (g : AnnularCInfFramedSphere M K) (φ : OrientationPreservingS2Diffeo) (w : SphereS2) :
    (g.reparamS2Step2 φ).core w = g.core (φ.toHomeo w) := rfl

lemma AnnularCInfFramedSphere.reparamS2_range_framingStep2 {K : Set M}
    (g : AnnularCInfFramedSphere M K) (φ : OrientationPreservingS2Diffeo) :
    Set.range (g.reparamS2Step2 φ).framing = Set.range g.framing := by
  ext m; constructor
  · rintro ⟨⟨w, v⟩, rfl⟩; exact ⟨(φ.toHomeo w, v), rfl⟩
  · rintro ⟨⟨w, v⟩, rfl⟩; exact ⟨(φ.toHomeo.symm w, v), by
      change g.framing (φ.toHomeo (φ.toHomeo.symm w), v) = g.framing (w, v)
      rw [φ.toHomeo.apply_symm_apply]⟩

lemma AnnularCInfFramedSphere.reparamS2_range_coreStep2 {K : Set M}
    (g : AnnularCInfFramedSphere M K) (φ : OrientationPreservingS2Diffeo) :
    Set.range (g.reparamS2Step2 φ).core = Set.range g.core := by
  ext m; constructor
  · rintro ⟨w, rfl⟩; exact ⟨φ.toHomeo w, rfl⟩
  · rintro ⟨w, rfl⟩; exact ⟨φ.toHomeo.symm w, by
      change g.core (φ.toHomeo (φ.toHomeo.symm w)) = g.core w
      rw [φ.toHomeo.apply_symm_apply]⟩

lemma AnnularCInfFramedSphere.reparamS2_framing_injStep2 {K : Set M}
    {g : AnnularCInfFramedSphere M K} (hg : Function.Injective g.framing)
    (φ : OrientationPreservingS2Diffeo) :
    Function.Injective (g.reparamS2Step2 φ).framing := fun a b hEq => by
  have h1 := hg hEq
  exact Prod.ext (φ.toHomeo.injective (congrArg Prod.fst h1)) (by simpa using congrArg Prod.snd h1)

lemma AnnularCInfFramedSphere.reparamS2_isRegularStep2 {K : Set M}
    {g : AnnularCInfFramedSphere M K} (hg : g.IsRegular)
    (φ : OrientationPreservingS2Diffeo) :
    (g.reparamS2Step2 φ).IsRegular := by
  intro w
  let T2 : Euc 2 → Euc 2 := fun u => sphereLocalInv4D (φ.toHomeo w) (φ.extFun (sphereLocalParam4D w u))
  let T4 : Euc4 → Euc4 := fun z => euc2ProdToEuc4 (T2 (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2)
  let z₀ : Euc4 := euc2ProdToEuc4 (sphereLocalCoord4D w, (0 : Euc 2))
  let z₁ : Euc4 := euc2ProdToEuc4 (sphereLocalCoord4D (φ.toHomeo w), (0 : Euc 2))
  have hT2_pt : T2 (sphereLocalCoord4D w) = sphereLocalCoord4D (φ.toHomeo w) := by
    dsimp only [T2]
    rw [sphereLocalParam4D_apply_coord, φ.extFun_eq, sphereLocalInv4D_self]
  have hT4_pt : T4 z₀ = z₁ := by
    simp only [T4, z₀, z₁, euc4ToEuc2Prod_euc2ProdToEuc4, hT2_pt]
  have hT2_cd : ContDiffAt ℝ ∞ T2 (sphereLocalCoord4D w) := by
    have h1 : ContDiffAt ℝ ∞ (fun u => φ.extFun (sphereLocalParam4D w u)) (sphereLocalCoord4D w) :=
      (φ.contDiffOn_extFun.contDiffAt (isOpen_ne.mem_nhds (sphereLocalParam4D_ne_zero w _))).comp
        (sphereLocalCoord4D w) (contDiff_sphereLocalParam4D w).contDiffAt
    have hval : φ.extFun (sphereLocalParam4D w (sphereLocalCoord4D w)) = (φ.toHomeo w).1 := by
      rw [sphereLocalParam4D_apply_coord, φ.extFun_eq]
    exact ContDiffAt.comp (g := sphereLocalInv4D (φ.toHomeo w)) (sphereLocalCoord4D w)
      (hval.symm ▸ contDiffAt_sphereLocalInv4D (φ.toHomeo w)) h1
  have hfst_cd : ContDiff ℝ ∞ (fun z : Euc4 => (euc4ToEuc2Prod z).1) :=
    contDiff_fst.comp euc4ProdCLEStep2.contDiff
  have hsnd_cd : ContDiff ℝ ∞ (fun z : Euc4 => (euc4ToEuc2Prod z).2) :=
    contDiff_snd.comp euc4ProdCLEStep2.contDiff
  have hz₀_fst : (euc4ToEuc2Prod z₀).1 = sphereLocalCoord4D w := by
    simp [z₀, euc4ToEuc2Prod_euc2ProdToEuc4]
  have hT2_at_z : ContDiffAt ℝ ∞ (fun z : Euc4 => T2 (euc4ToEuc2Prod z).1) z₀ := by
    have h1 : ContDiffAt ℝ ∞ T2 ((fun z : Euc4 => (euc4ToEuc2Prod z).1) z₀) := by
      dsimp only; rw [hz₀_fst]; exact hT2_cd
    exact h1.comp z₀ (hfst_cd.contDiffAt (x := z₀))
  have hT4_cd : ContDiffAt ℝ ∞ T4 z₀ :=
    euc4ProdCLEStep2.symm.contDiff.contDiffAt.comp z₀ (hT2_at_z.prodMk hsnd_cd.contDiffAt)
  have hT4_bij : Function.Bijective (fderiv ℝ T4 z₀) := by
    have hT2_bij : Function.Bijective (fderiv ℝ T2 (sphereLocalCoord4D w)) :=
      bijective_of_det_ne_zero_step2 (φ.det_pos w).ne'
    have hfd : fderiv ℝ T4 z₀ =
        euc4ProdCLEStep2.symm.toContinuousLinearMap.comp
          (((fderiv ℝ T2 (sphereLocalCoord4D w)).prodMap (ContinuousLinearMap.id ℝ (Euc 2))).comp
            euc4ProdCLEStep2.toContinuousLinearMap) := by
      have h1 : HasFDerivAt (fun z : Euc4 => T2 (euc4ToEuc2Prod z).1)
          ((fderiv ℝ T2 (sphereLocalCoord4D w)).comp
            ((ContinuousLinearMap.fst ℝ (Euc 2) (Euc 2)).comp euc4ProdCLEStep2.toContinuousLinearMap)) z₀ := by
        have hfst : HasFDerivAt (fun z : Euc4 => (euc4ToEuc2Prod z).1)
            ((ContinuousLinearMap.fst ℝ (Euc 2) (Euc 2)).comp euc4ProdCLEStep2.toContinuousLinearMap) z₀ :=
          ((ContinuousLinearMap.fst ℝ (Euc 2) (Euc 2)).comp euc4ProdCLEStep2.toContinuousLinearMap).hasFDerivAt
        have h2 : HasFDerivAt T2 (fderiv ℝ T2 (sphereLocalCoord4D w))
            ((fun z : Euc4 => (euc4ToEuc2Prod z).1) z₀) := by
          dsimp only; rw [hz₀_fst]; exact (hT2_cd.differentiableAt (by simp)).hasFDerivAt
        exact h2.comp z₀ hfst
      have h2 : HasFDerivAt (fun z : Euc4 => (euc4ToEuc2Prod z).2)
          ((ContinuousLinearMap.snd ℝ (Euc 2) (Euc 2)).comp euc4ProdCLEStep2.toContinuousLinearMap) z₀ :=
        ((ContinuousLinearMap.snd ℝ (Euc 2) (Euc 2)).comp euc4ProdCLEStep2.toContinuousLinearMap).hasFDerivAt
      have h3 : HasFDerivAt T4
          (euc4ProdCLEStep2.symm.toContinuousLinearMap.comp
            (((fderiv ℝ T2 (sphereLocalCoord4D w)).comp
              ((ContinuousLinearMap.fst ℝ (Euc 2) (Euc 2)).comp euc4ProdCLEStep2.toContinuousLinearMap)).prod
             ((ContinuousLinearMap.snd ℝ (Euc 2) (Euc 2)).comp euc4ProdCLEStep2.toContinuousLinearMap))) z₀ :=
        euc4ProdCLEStep2.symm.hasFDerivAt.comp z₀ (h1.prodMk h2)
      rw [h3.fderiv]
      ext z
      change (euc4ProdCLEStep2.symm ((fderiv ℝ T2 (sphereLocalCoord4D w)) (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2)) _ =
        (euc4ProdCLEStep2.symm ((fderiv ℝ T2 (sphereLocalCoord4D w)) (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2)) _
      rfl
    rw [hfd]
    exact euc4ProdCLEStep2.symm.bijective.comp ((hT2_bij.prodMap Function.bijective_id).comp euc4ProdCLEStep2.bijective)
  have hev : (chartAt Euc4 ((g.reparamS2Step2 φ).core w) ∘ annularLocalFramedMap4D (g.reparamS2Step2 φ) w) =ᶠ[𝓝 z₀]
      ((chartAt Euc4 (g.core (φ.toHomeo w)) ∘ annularLocalFramedMap4D g (φ.toHomeo w)) ∘ T4) := by
    have hopen : IsOpen {u : Euc 2 | if 0 ≤ (φ.toHomeo w).1 2
        then -1 < (φ.extFun (sphereLocalParam4D w u)) 2
        else (φ.extFun (sphereLocalParam4D w u)) 2 < 1} := by
      have hcont : Continuous (fun u : Euc 2 => (φ.extFun (sphereLocalParam4D w u)) 2) :=
        (PiLp.continuous_apply 2 _ 2).comp
          (φ.contDiffOn_extFun.continuousOn.comp_continuous (contDiff_sphereLocalParam4D w).continuous
            (fun u => sphereLocalParam4D_ne_zero w u))
      split_ifs
      · exact isOpen_Ioi.preimage hcont
      · exact isOpen_Iio.preimage hcont
    have h0 : sphereLocalCoord4D w ∈ {u : Euc 2 | if 0 ≤ (φ.toHomeo w).1 2
        then -1 < (φ.extFun (sphereLocalParam4D w u)) 2
        else (φ.extFun (sphereLocalParam4D w u)) 2 < 1} := by
      dsimp only [mem_ofPred_eq]
      rw [sphereLocalParam4D_apply_coord, φ.extFun_eq]
      split_ifs with h <;> linarith
    have hev_u := hopen.mem_nhds h0
    have hev_z := (hfst_cd.continuous.continuousAt (x := z₀)).preimage_mem_nhds
      (by simpa [z₀, euc4ToEuc2Prod_euc2ProdToEuc4] using hev_u)
    filter_upwards [hev_z] with z hz
    change chartAt Euc4 (g.core (φ.toHomeo w))
        (g.extMap (φ.extFun (sphereLocalParam4D w (euc4ToEuc2Prod z).1), (euc4ToEuc2Prod z).2)) =
      chartAt Euc4 (g.core (φ.toHomeo w))
        (g.extMap (sphereLocalParam4D (φ.toHomeo w) (T2 (euc4ToEuc2Prod z).1), (euc4ToEuc2Prod z).2))
    have hmem : φ.extFun (sphereLocalParam4D w (euc4ToEuc2Prod z).1) ∈ SphereS2 := by
      let q : SphereS2 := ⟨sphereLocalParam4D w (euc4ToEuc2Prod z).1, sphereLocalParam4D_mem_sphere w _⟩
      rw [φ.extFun_eq q]; exact (φ.toHomeo q).2
    have hz' : if 0 ≤ (φ.toHomeo w).1 2
        then -1 < (φ.extFun (sphereLocalParam4D w (euc4ToEuc2Prod z).1)) 2
        else (φ.extFun (sphereLocalParam4D w (euc4ToEuc2Prod z).1)) 2 < 1 := hz
    have hinv := sphereLocalParam4D_sphereLocalInv4D (φ.toHomeo w) hmem (by split_ifs at hz' ⊢ <;> linarith)
    dsimp only [T2]
    rw [hinv]
  have hfd_tot : fderiv ℝ (chartAt Euc4 ((g.reparamS2Step2 φ).core w) ∘ annularLocalFramedMap4D (g.reparamS2Step2 φ) w) z₀ =
      (fderiv ℝ (chartAt Euc4 (g.core (φ.toHomeo w)) ∘ annularLocalFramedMap4D g (φ.toHomeo w)) z₁).comp
        (fderiv ℝ T4 z₀) := by
    rw [hev.fderiv_eq]
    have h := fderiv_comp z₀
      (by rw [hT4_pt]; exact (contDiffAt_chart_annularLocalFramedMap4D g (φ.toHomeo w)).differentiableAt (by simp))
      (hT4_cd.differentiableAt (by simp))
    rwa [hT4_pt] at h
  change Function.Bijective (fderiv ℝ (chartAt Euc4 ((g.reparamS2Step2 φ).core w) ∘
    annularLocalFramedMap4D (g.reparamS2Step2 φ) w) z₀)
  rw [hfd_tot]
  exact (hg (φ.toHomeo w)).comp hT4_bij

/-- Orientation-preserving `S²` reparametrization preserves `manifoldTransverseSign4D` on the right! -/
theorem manifoldTransverseSign4D_annular_reparamS2_rightStep2
    (orient : SmoothOrientation4D M) {K : Set M}
    (g : AnnularCInfFramedSphere M K) (φ : OrientationPreservingS2Diffeo)
    (α : Euc 2 → M) (x : Euc 2) (w : SphereS2) (hEq : α x = g.core (φ.toHomeo w)) :
    manifoldTransverseSign4D orient α (annularLocalCoreMap4D (g.reparamS2Step2 φ) w)
      x (sphereLocalCoord4D w) =
    manifoldTransverseSign4D orient α (annularLocalCoreMap4D g (φ.toHomeo w))
      x (sphereLocalCoord4D (φ.toHomeo w)) := by
  let T2 : Euc 2 → Euc 2 := fun u => sphereLocalInv4D (φ.toHomeo w) (φ.extFun (sphereLocalParam4D w u))
  have hT2_pt : T2 (sphereLocalCoord4D w) = sphereLocalCoord4D (φ.toHomeo w) := by
    dsimp only [T2]; rw [sphereLocalParam4D_apply_coord, φ.extFun_eq, sphereLocalInv4D_self]
  have hT2_cd : ContDiffAt ℝ ∞ T2 (sphereLocalCoord4D w) := by
    have h1 : ContDiffAt ℝ ∞ (fun u => φ.extFun (sphereLocalParam4D w u)) (sphereLocalCoord4D w) :=
      (φ.contDiffOn_extFun.contDiffAt (isOpen_ne.mem_nhds (sphereLocalParam4D_ne_zero w _))).comp
        (sphereLocalCoord4D w) (contDiff_sphereLocalParam4D w).contDiffAt
    have hval : φ.extFun (sphereLocalParam4D w (sphereLocalCoord4D w)) = (φ.toHomeo w).1 := by
      rw [sphereLocalParam4D_apply_coord, φ.extFun_eq]
    exact ContDiffAt.comp (g := sphereLocalInv4D (φ.toHomeo w)) (sphereLocalCoord4D w)
      (hval.symm ▸ contDiffAt_sphereLocalInv4D (φ.toHomeo w)) h1
  have hev : annularLocalCoreMap4D (g.reparamS2Step2 φ) w =ᶠ[𝓝 (sphereLocalCoord4D w)]
      (annularLocalCoreMap4D g (φ.toHomeo w) ∘ T2) := by
    have hopen : IsOpen {u : Euc 2 | if 0 ≤ (φ.toHomeo w).1 2
        then -1 < (φ.extFun (sphereLocalParam4D w u)) 2
        else (φ.extFun (sphereLocalParam4D w u)) 2 < 1} := by
      have hcont : Continuous (fun u : Euc 2 => (φ.extFun (sphereLocalParam4D w u)) 2) :=
        (PiLp.continuous_apply 2 _ 2).comp
          (φ.contDiffOn_extFun.continuousOn.comp_continuous (contDiff_sphereLocalParam4D w).continuous
            (fun u => sphereLocalParam4D_ne_zero w u))
      split_ifs
      · exact isOpen_Ioi.preimage hcont
      · exact isOpen_Iio.preimage hcont
    have h0 : sphereLocalCoord4D w ∈ {u : Euc 2 | if 0 ≤ (φ.toHomeo w).1 2
        then -1 < (φ.extFun (sphereLocalParam4D w u)) 2
        else (φ.extFun (sphereLocalParam4D w u)) 2 < 1} := by
      dsimp only [mem_ofPred_eq]
      rw [sphereLocalParam4D_apply_coord, φ.extFun_eq]
      split_ifs with h <;> linarith
    filter_upwards [hopen.mem_nhds h0] with u hu
    change g.extMap (φ.extFun (sphereLocalParam4D w u), 0) =
      g.extMap (sphereLocalParam4D (φ.toHomeo w) (T2 u), 0)
    have hmem : φ.extFun (sphereLocalParam4D w u) ∈ SphereS2 := by
      let q : SphereS2 := ⟨sphereLocalParam4D w u, sphereLocalParam4D_mem_sphere w u⟩
      rw [φ.extFun_eq q]; exact (φ.toHomeo q).2
    rw [show sphereLocalParam4D (φ.toHomeo w) (T2 u) = φ.extFun (sphereLocalParam4D w u) from
      sphereLocalParam4D_sphereLocalInv4D (φ.toHomeo w) hmem (by split_ifs at hu ⊢ <;> linarith)]
  dsimp only [manifoldTransverseSign4D]
  congr 1
  let e := chartAt Euc4 (α x)
  have hfd_eq : fderiv ℝ (e ∘ annularLocalCoreMap4D (g.reparamS2Step2 φ) w) (sphereLocalCoord4D w) =
      fderiv ℝ ((e ∘ annularLocalCoreMap4D g (φ.toHomeo w)) ∘ T2) (sphereLocalCoord4D w) :=
    (hev.fun_comp e).fderiv_eq
  have htd_eq : transverseSign (show 2 + 2 = 4 by norm_num) (e ∘ α)
        (e ∘ annularLocalCoreMap4D (g.reparamS2Step2 φ) w) x (sphereLocalCoord4D w) =
      transverseSign (show 2 + 2 = 4 by norm_num) (e ∘ α)
        ((e ∘ annularLocalCoreMap4D g (φ.toHomeo w)) ∘ T2) x (sphereLocalCoord4D w) := by
    unfold transverseSign transverseDiffMap; rw [hfd_eq]
  rw [htd_eq]
  have hf₂_diff : DifferentiableAt ℝ (e ∘ annularLocalCoreMap4D g (φ.toHomeo w))
      (T2 (sphereLocalCoord4D w)) := by
    rw [hT2_pt]
    have hsrc : annularLocalCoreMap4D g (φ.toHomeo w) (sphereLocalCoord4D (φ.toHomeo w)) ∈ e.source := by
      rw [annularLocalCoreMap4D_apply_coord, ← hEq]; exact mem_chart_source Euc4 _
    have hmd := ((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (α x))).contMDiffAt
      (e.open_source.mem_nhds hsrc)).comp (sphereLocalCoord4D (φ.toHomeo w))
      (contMDiff_annularLocalCoreMap4D g (φ.toHomeo w)).contMDiffAt
    exact (contMDiffAt_iff_contDiffAt.mp hmd).differentiableAt (by simp)
  rw [transverseSign_comp_right_pos_det hf₂_diff (hT2_cd.differentiableAt (by simp)) (φ.det_pos w), hT2_pt]

/-- Orientation-preserving `S²` reparametrization preserves `annularSphereAlgInter` identically! -/
theorem annularSphereAlgInter_reparamS2_rightStep2 (orient : SmoothOrientation4D M) {K₁ K₂ : Set M}
    (S : AnnularCInfFramedSphere M K₁) (T : AnnularCInfFramedSphere M K₂)
    (φ : OrientationPreservingS2Diffeo)
    (hfin : {p : SphereS2 × SphereS2 | S.core p.1 = T.core p.2}.Finite) :
    ∃ hfinP : {p : SphereS2 × SphereS2 | S.core p.1 = (T.reparamS2Step2 φ).core p.2}.Finite,
      annularSphereAlgInter orient S (T.reparamS2Step2 φ) hfinP =
        annularSphereAlgInter orient S T hfin := by
  let eRep : ↥{p : SphereS2 × SphereS2 | S.core p.1 = (T.reparamS2Step2 φ).core p.2} ≃
      ↥{p : SphereS2 × SphereS2 | S.core p.1 = T.core p.2} :=
    { toFun := fun p => ⟨(p.1.1, φ.toHomeo p.1.2), p.2⟩
      invFun := fun q => ⟨(q.1.1, φ.toHomeo.symm q.1.2), by
        change S.core q.1.1 = T.core (φ.toHomeo (φ.toHomeo.symm q.1.2))
        rw [φ.toHomeo.apply_symm_apply]; exact q.2⟩
      left_inv := fun p => Subtype.ext (Prod.ext rfl (φ.toHomeo.left_inv _))
      right_inv := fun q => Subtype.ext (Prod.ext rfl (φ.toHomeo.right_inv _)) }
  have := hfin.to_subtype
  have hfinP : {p : SphereS2 × SphereS2 | S.core p.1 = (T.reparamS2Step2 φ).core p.2}.Finite :=
    Set.finite_coe_iff.mp (Finite.of_equiv _ eRep.symm)
  refine ⟨hfinP, ?_⟩
  unfold annularSphereAlgInter
  have hcomp := @Equiv.sum_comp _ _ ℤ hfinP.fintype hfin.fintype inferInstance eRep
    (fun q : ↥{p : SphereS2 × SphereS2 | S.core p.1 = T.core p.2} =>
      manifoldTransverseSign4D orient (annularLocalCoreMap4D S q.1.1) (annularLocalCoreMap4D T q.1.2)
        (sphereLocalCoord4D q.1.1) (sphereLocalCoord4D q.1.2))
  rw [← hcomp]
  apply Finset.sum_congr rfl
  intro p _
  have hEq : annularLocalCoreMap4D S p.1.1 (sphereLocalCoord4D p.1.1) = T.core (φ.toHomeo p.1.2) := by
    rw [annularLocalCoreMap4D_apply_coord]; exact p.2
  exact manifoldTransverseSign4D_annular_reparamS2_rightStep2 orient T φ
    (annularLocalCoreMap4D S p.1.1) (sphereLocalCoord4D p.1.1) p.1.2 hEq

/-- Composition of orientation-preserving `S²` diffeomorphisms. -/
def OrientationPreservingS2Diffeo.comp (φ₂ φ₁ : OrientationPreservingS2Diffeo) :
    OrientationPreservingS2Diffeo where
  toHomeo := φ₁.toHomeo.trans φ₂.toHomeo
  extFun := φ₂.extFun ∘ φ₁.extFun
  extInv := φ₁.extInv ∘ φ₂.extInv
  contDiffOn_extFun := φ₂.contDiffOn_extFun.comp φ₁.contDiffOn_extFun (fun _ hx => φ₁.maps_ne_zero _ hx)
  contDiffOn_extInv := φ₁.contDiffOn_extInv.comp φ₂.contDiffOn_extInv (fun _ hx => φ₂.inv_maps_ne_zero _ hx)
  maps_ne_zero := fun x hx => φ₂.maps_ne_zero _ (φ₁.maps_ne_zero x hx)
  inv_maps_ne_zero := fun x hx => φ₁.inv_maps_ne_zero _ (φ₂.inv_maps_ne_zero x hx)
  extFun_eq := fun w => by simp [φ₁.extFun_eq, φ₂.extFun_eq]
  extInv_eq := fun w => by simp [φ₁.extInv_eq, φ₂.extInv_eq]
  det_pos := fun w => by
    let T1 : Euc 2 → Euc 2 := fun u => sphereLocalInv4D (φ₁.toHomeo w) (φ₁.extFun (sphereLocalParam4D w u))
    let T2 : Euc 2 → Euc 2 := fun u => sphereLocalInv4D (φ₂.toHomeo (φ₁.toHomeo w))
      (φ₂.extFun (sphereLocalParam4D (φ₁.toHomeo w) u))
    have hT1_pt : T1 (sphereLocalCoord4D w) = sphereLocalCoord4D (φ₁.toHomeo w) := by
      dsimp only [T1]; rw [sphereLocalParam4D_apply_coord, φ₁.extFun_eq, sphereLocalInv4D_self]
    have hT1_cd : ContDiffAt ℝ ∞ T1 (sphereLocalCoord4D w) := by
      have h1 : ContDiffAt ℝ ∞ (fun u => φ₁.extFun (sphereLocalParam4D w u)) (sphereLocalCoord4D w) :=
        (φ₁.contDiffOn_extFun.contDiffAt (isOpen_ne.mem_nhds (sphereLocalParam4D_ne_zero w _))).comp
          (sphereLocalCoord4D w) (contDiff_sphereLocalParam4D w).contDiffAt
      have hval : φ₁.extFun (sphereLocalParam4D w (sphereLocalCoord4D w)) = (φ₁.toHomeo w).1 := by
        rw [sphereLocalParam4D_apply_coord, φ₁.extFun_eq]
      exact ContDiffAt.comp (g := sphereLocalInv4D (φ₁.toHomeo w)) (sphereLocalCoord4D w)
        (hval.symm ▸ contDiffAt_sphereLocalInv4D (φ₁.toHomeo w)) h1
    have hT2_cd : ContDiffAt ℝ ∞ T2 (sphereLocalCoord4D (φ₁.toHomeo w)) := by
      have h1 : ContDiffAt ℝ ∞ (fun u => φ₂.extFun (sphereLocalParam4D (φ₁.toHomeo w) u))
          (sphereLocalCoord4D (φ₁.toHomeo w)) :=
        (φ₂.contDiffOn_extFun.contDiffAt (isOpen_ne.mem_nhds (sphereLocalParam4D_ne_zero _ _))).comp
          (sphereLocalCoord4D (φ₁.toHomeo w)) (contDiff_sphereLocalParam4D _).contDiffAt
      have hval : φ₂.extFun (sphereLocalParam4D (φ₁.toHomeo w) (sphereLocalCoord4D (φ₁.toHomeo w))) =
          (φ₂.toHomeo (φ₁.toHomeo w)).1 := by
        rw [sphereLocalParam4D_apply_coord, φ₂.extFun_eq]
      exact ContDiffAt.comp (g := sphereLocalInv4D (φ₂.toHomeo (φ₁.toHomeo w)))
        (sphereLocalCoord4D (φ₁.toHomeo w))
        (hval.symm ▸ contDiffAt_sphereLocalInv4D (φ₂.toHomeo (φ₁.toHomeo w))) h1
    have hev : (fun u : Euc 2 => sphereLocalInv4D (φ₂.toHomeo (φ₁.toHomeo w))
        (φ₂.extFun (φ₁.extFun (sphereLocalParam4D w u)))) =ᶠ[𝓝 (sphereLocalCoord4D w)] (T2 ∘ T1) := by
      have hopen : IsOpen {u : Euc 2 | if 0 ≤ (φ₁.toHomeo w).1 2
          then -1 < (φ₁.extFun (sphereLocalParam4D w u)) 2
          else (φ₁.extFun (sphereLocalParam4D w u)) 2 < 1} := by
        have hcont : Continuous (fun u : Euc 2 => (φ₁.extFun (sphereLocalParam4D w u)) 2) :=
          (PiLp.continuous_apply 2 _ 2).comp
            (φ₁.contDiffOn_extFun.continuousOn.comp_continuous (contDiff_sphereLocalParam4D w).continuous
              (fun u => sphereLocalParam4D_ne_zero w u))
        split_ifs
        · exact isOpen_Ioi.preimage hcont
        · exact isOpen_Iio.preimage hcont
      have h0 : sphereLocalCoord4D w ∈ {u : Euc 2 | if 0 ≤ (φ₁.toHomeo w).1 2
          then -1 < (φ₁.extFun (sphereLocalParam4D w u)) 2
          else (φ₁.extFun (sphereLocalParam4D w u)) 2 < 1} := by
        dsimp only [mem_ofPred_eq]; rw [sphereLocalParam4D_apply_coord, φ₁.extFun_eq]
        split_ifs with h <;> linarith
      filter_upwards [hopen.mem_nhds h0] with u hu
      have hmem : φ₁.extFun (sphereLocalParam4D w u) ∈ SphereS2 := by
        let q : SphereS2 := ⟨sphereLocalParam4D w u, sphereLocalParam4D_mem_sphere w u⟩
        rw [φ₁.extFun_eq q]; exact (φ₁.toHomeo q).2
      dsimp only [Function.comp_def, T2, T1]
      rw [sphereLocalParam4D_sphereLocalInv4D (φ₁.toHomeo w) hmem (by split_ifs at hu ⊢ <;> linarith)]
    have hfd : fderiv ℝ (fun u : Euc 2 => sphereLocalInv4D (φ₂.toHomeo (φ₁.toHomeo w))
        (φ₂.extFun (φ₁.extFun (sphereLocalParam4D w u)))) (sphereLocalCoord4D w) =
        (fderiv ℝ T2 (sphereLocalCoord4D (φ₁.toHomeo w))).comp (fderiv ℝ T1 (sphereLocalCoord4D w)) := by
      rw [hev.fderiv_eq]
      have h := fderiv_comp (sphereLocalCoord4D w)
        (by rw [hT1_pt]; exact hT2_cd.differentiableAt (by simp))
        (hT1_cd.differentiableAt (by simp))
      rwa [hT1_pt] at h
    change 0 < LinearMap.det (fderiv ℝ (fun u : Euc 2 => sphereLocalInv4D (φ₂.toHomeo (φ₁.toHomeo w))
        (φ₂.extFun (φ₁.extFun (sphereLocalParam4D w u)))) (sphereLocalCoord4D w)).toLinearMap
    rw [hfd]
    change 0 < LinearMap.det ((fderiv ℝ T2 (sphereLocalCoord4D (φ₁.toHomeo w))).toLinearMap.comp
      (fderiv ℝ T1 (sphereLocalCoord4D w)).toLinearMap)
    rw [LinearMap.det_comp]
    exact mul_pos (φ₂.det_pos (φ₁.toHomeo w)) (φ₁.det_pos w)

/-- Helper: positive Jacobian determinant for `sphereEqTransitionStep2` on `Euc 2 \ {0}`. -/
lemma det_fderiv_sphereEqTransition_pos_step2 {u : Euc 2} (hu : u ≠ 0) :
    0 < LinearMap.det (fderiv ℝ sphereEqTransitionStep2 u).toLinearMap := by
  have hr2 : 0 < u 0 ^ 2 + u 1 ^ 2 := by
    by_contra hle; push Not at hle
    have h0 : u 0 = 0 := by nlinarith [sq_nonneg (u 0), sq_nonneg (u 1)]
    have h1 : u 1 = 0 := by nlinarith [sq_nonneg (u 0), sq_nonneg (u 1)]
    exact hu (by ext i; fin_cases i <;> assumption)
  let r2 := u 0 ^ 2 + u 1 ^ 2
  have hr2_ne : r2 ≠ 0 := hr2.ne'
  have hfun : sphereEqTransitionStep2 = fun z : Euc 2 =>
      WithLp.toLp 2 ![z 0 / (z 0 ^ 2 + z 1 ^ 2), -(z 1 / (z 0 ^ 2 + z 1 ^ 2))] := by
    funext z; ext i; fin_cases i <;>
      simp [sphereEqTransitionStep2, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
  let A : ℝ := (u 1 ^ 2 - u 0 ^ 2) / r2 ^ 2
  let B : ℝ := -(2 * u 0 * u 1) / r2 ^ 2
  let L' : Euc 2 →L[ℝ] Euc 2 := LinearMap.toContinuousLinearMap
    { toFun := fun v => WithLp.toLp 2 ![A * v 0 + B * v 1, (-B) * v 0 + A * v 1]
      map_add' := fun a b => by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun c a => by ext i; fin_cases i <;> simp <;> ring }
  have hp0 : HasFDerivAt (fun z : Euc 2 => z 0) (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) u :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt
  have hp1 : HasFDerivAt (fun z : Euc 2 => z 1) (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) u :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt
  have hden : HasFDerivAt (fun z : Euc 2 => z 0 ^ 2 + z 1 ^ 2)
      ((2 * u 0) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
       (2 * u 1) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) u := by
    have h0 : HasFDerivAt (fun z : Euc 2 => z 0 ^ 2) ((2 * u 0) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) u :=
      (hp0.pow 2).congr_fderiv (by ext v; simp)
    have h1 : HasFDerivAt (fun z : Euc 2 => z 1 ^ 2) ((2 * u 1) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) u :=
      (hp1.pow 2).congr_fderiv (by ext v; simp)
    exact h0.add h1
  have hf0 : HasFDerivAt (fun z : Euc 2 => z 0 / (z 0 ^ 2 + z 1 ^ 2))
      (A • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) + B • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) u := by
    refine (hasFDerivAt_div_step2 hp0 hden hr2_ne).congr_fderiv ?_
    ext v; simp only [add_apply, sub_apply, smul_apply, proj_apply_step2, smul_eq_mul, A, B, r2]
    field_simp [hr2_ne]; ring
  have hf1 : HasFDerivAt (fun z : Euc 2 => -(z 1 / (z 0 ^ 2 + z 1 ^ 2)))
      ((-B) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) + A • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) u := by
    refine ((hasFDerivAt_div_step2 hp1 hden hr2_ne).neg).congr_fderiv ?_
    ext v; simp only [add_apply, sub_apply, neg_apply, smul_apply, proj_apply_step2, smul_eq_mul, A, B, r2]
    field_simp [hr2_ne]; ring
  have htot : HasFDerivAt sphereEqTransitionStep2 L' u := by
    rw [hfun]
    have hpi : HasFDerivAt (fun z : Euc 2 => fun i : Fin 2 => ![z 0 / (z 0 ^ 2 + z 1 ^ 2),
        -(z 1 / (z 0 ^ 2 + z 1 ^ 2))] i)
        (ContinuousLinearMap.pi fun i => match i with
          | 0 => A • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) + B • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)
          | 1 => (-B) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) + A • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) u :=
      hasFDerivAt_pi.mpr fun i => by fin_cases i; exact hf0; exact hf1
    exact ((EuclideanSpace.equiv (Fin 2) ℝ).symm.hasFDerivAt.comp u hpi).congr_fderiv (by
      ext v i; fin_cases i <;> simp [L'])
  rw [htot.fderiv]
  let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  rw [← LinearMap.det_toMatrix b, Matrix.det_fin_two]
  have h00 : LinearMap.toMatrix b b L'.toLinearMap 0 0 = A := by
    dsimp only [b]; rw [toMatrix_basisFun_apply_step2]; simp [L', EuclideanSpace.single]
  have h01 : LinearMap.toMatrix b b L'.toLinearMap 0 1 = B := by
    dsimp only [b]; rw [toMatrix_basisFun_apply_step2]; simp [L', EuclideanSpace.single]
  have h10 : LinearMap.toMatrix b b L'.toLinearMap 1 0 = -B := by
    dsimp only [b]; rw [toMatrix_basisFun_apply_step2]; simp [L', EuclideanSpace.single]
  have h11 : LinearMap.toMatrix b b L'.toLinearMap 1 1 = A := by
    dsimp only [b]; rw [toMatrix_basisFun_apply_step2]; simp [L', EuclideanSpace.single]
  rw [h00, h01, h10, h11]
  have hpos : A * A - B * (-B) = 1 / r2 ^ 2 := by
    dsimp only [A, B, r2]; field_simp [hr2_ne]; ring
  rw [hpos]; positivity

/-- Helper: if a smooth map `φ_ext : Euc 3 → Euc 3` never swaps north & south poles and has
positive Jacobian determinant in BOTH the northern (`sphereUPlus ∘ φ ∘ sphereS2HemispherePlus`) and
southern (`sphereUMinus ∘ φ ∘ sphereS2HemisphereMinusOriented`) stereographic charts, then it has
positive Jacobian determinant in EVERY `sphereLocalInv4D` / `sphereLocalParam4D` chart! -/
private lemma det_pos_of_hemisphere_charts {φ_ext : Euc 3 → Euc 3} {φ_h : SphereS2 ≃ₜ SphereS2}
    (hcont : ContDiffOn ℝ ∞ φ_ext {x : Euc 3 | x ≠ 0})
    (heq : ∀ w : SphereS2, φ_ext w.1 = (φ_h w).1)
    (hno_NS : ∀ w : SphereS2, w.1 2 = 1 → -1 < (φ_h w).1 2)
    (hno_SN : ∀ w : SphereS2, w.1 2 = -1 → (φ_h w).1 2 < 1)
    (hplus : ∀ u : Euc 2, -1 < (φ_ext (sphereS2HemispherePlus u)) 2 →
      0 < LinearMap.det (fderiv ℝ (fun z : Euc 2 =>
        sphereUPlus ⟨φ_ext (sphereS2HemispherePlus z), by
          rw [heq ⟨sphereS2HemispherePlus z, sphereS2HemispherePlus_mem_sphere z⟩]; exact (φ_h _).2⟩) u).toLinearMap)
    (hminus : ∀ u : Euc 2, (φ_ext (sphereS2HemisphereMinusOriented u)) 2 < 1 →
      0 < LinearMap.det (fderiv ℝ (fun z : Euc 2 =>
        sphereUMinus ⟨φ_ext (sphereS2HemisphereMinusOriented z), by
          rw [heq ⟨sphereS2HemisphereMinusOriented z, sphereS2HemisphereMinusOriented_mem_sphere z⟩]; exact (φ_h _).2⟩) u).toLinearMap) :
    ∀ w : SphereS2,
      0 < LinearMap.det (fderiv ℝ (fun u : Euc 2 =>
        sphereLocalInv4D (φ_h w) (φ_ext (sphereLocalParam4D w u))) (sphereLocalCoord4D w)).toLinearMap := by
  intro w
  let y := φ_h w
  have hval : φ_ext (sphereLocalParam4D w (sphereLocalCoord4D w)) = y.1 := by
    rw [sphereLocalParam4D_apply_coord, heq]
  have hT_cd_of : ∀ {u₀ : Euc 2}, u₀ ≠ 0 → ContDiffAt ℝ ∞ sphereEqTransitionStep2 u₀ := fun {u₀} hu => by
    have hfun : sphereEqTransitionStep2 = fun z : Euc 2 =>
        WithLp.toLp 2 ![z 0 / (z 0 ^ 2 + z 1 ^ 2), -(z 1 / (z 0 ^ 2 + z 1 ^ 2))] := by
      funext z; ext i; fin_cases i <;>
        simp [sphereEqTransitionStep2, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
    rw [hfun]
    have hr2 : u₀ 0 ^ 2 + u₀ 1 ^ 2 ≠ 0 := fun h0 => hu (by
      ext i; fin_cases i
      · change u₀ 0 = 0; nlinarith [sq_nonneg (u₀ 0), sq_nonneg (u₀ 1)]
      · change u₀ 1 = 0; nlinarith [sq_nonneg (u₀ 0), sq_nonneg (u₀ 1)])
    have hc : ∀ j : Fin 2, ContDiffAt ℝ ∞ (fun z : Euc 2 => z j) u₀ := fun j =>
      (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.contDiffAt
    have hden := ((hc 0).pow 2).add ((hc 1).pow 2)
    exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.contDiffAt.comp _
      (contDiffAt_pi.mpr fun i => by fin_cases i; exact (hc 0).div hden hr2; exact ((hc 1).div hden hr2).neg)
  have hswitch_PM : ∀ {f : Euc 2 → Euc 3} {u₀ : Euc 2}
      (hmem : ∀ u, f u ∈ SphereS2), ContDiffAt ℝ ∞ f u₀ → -1 < (f u₀) 2 → (f u₀) 2 < 1 →
      0 < LinearMap.det (fderiv ℝ (fun z => sphereUPlus ⟨f z, hmem z⟩) u₀).toLinearMap →
      0 < LinearMap.det (fderiv ℝ (fun z => sphereUMinus ⟨f z, hmem z⟩) u₀).toLinearMap := by
    intro f u₀ hmem hcd hgt hlt hpos
    let gP : Euc 2 → Euc 2 := fun z => sphereUPlus ⟨f z, hmem z⟩
    let gM : Euc 2 → Euc 2 := fun z => sphereUMinus ⟨f z, hmem z⟩
    have hgP_cd : ContDiffAt ℝ ∞ gP u₀ := by
      have hc : ∀ j : Fin 3, ContDiffAt ℝ ∞ (fun z => (f z) j) u₀ := fun j =>
        (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.contDiffAt.comp u₀ hcd
      have hd : (1 : ℝ) + (f u₀) 2 ≠ 0 := by linarith
      exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.contDiffAt.comp u₀
        (contDiffAt_pi.mpr fun i => by fin_cases i; exact (hc 0).div (contDiffAt_const.add (hc 2)) hd
                                       exact (hc 1).div (contDiffAt_const.add (hc 2)) hd)
    have hgP_ne : gP u₀ ≠ 0 := by
      intro h0
      have hsq := sphereS2_norm_sq_coords ⟨f u₀, hmem u₀⟩
      have hp : (1 : ℝ) + (f u₀) 2 ≠ 0 := by linarith
      have f0 := (div_eq_zero_iff.mp (congrFun (congrArg WithLp.ofLp h0) 0)).resolve_right hp
      have f1 := (div_eq_zero_iff.mp (congrFun (congrArg WithLp.ofLp h0) 1)).resolve_right hp
      nlinarith
    have hev : gM =ᶠ[𝓝 u₀] sphereEqTransitionStep2 ∘ gP := by
      have h1 : ∀ᶠ z in 𝓝 u₀, -1 < (f z) 2 ∧ (f z) 2 < 1 :=
        ((PiLp.continuous_apply 2 _ 2).continuousAt.comp hcd.continuousAt).eventually
          (isOpen_Ioo.mem_nhds ⟨hgt, hlt⟩)
      filter_upwards [h1] with z ⟨hz1, hz2⟩
      exact (sphereEqTransitionStep2_coord (y := ⟨f z, hmem z⟩) hz2 hz1).symm
    change 0 < LinearMap.det (fderiv ℝ gM u₀).toLinearMap
    rw [hev.fderiv_eq, fderiv_comp u₀ ((hT_cd_of hgP_ne).differentiableAt (by simp))
      (hgP_cd.differentiableAt (by simp))]
    change 0 < LinearMap.det ((fderiv ℝ sphereEqTransitionStep2 (gP u₀)).toLinearMap.comp
      (fderiv ℝ gP u₀).toLinearMap)
    rw [LinearMap.det_comp]
    exact mul_pos (det_fderiv_sphereEqTransition_pos_step2 hgP_ne) hpos
  have hswitch_MP : ∀ {f : Euc 2 → Euc 3} {u₀ : Euc 2}
      (hmem : ∀ u, f u ∈ SphereS2), ContDiffAt ℝ ∞ f u₀ → -1 < (f u₀) 2 → (f u₀) 2 < 1 →
      0 < LinearMap.det (fderiv ℝ (fun z => sphereUMinus ⟨f z, hmem z⟩) u₀).toLinearMap →
      0 < LinearMap.det (fderiv ℝ (fun z => sphereUPlus ⟨f z, hmem z⟩) u₀).toLinearMap := by
    intro f u₀ hmem hcd hgt hlt hpos
    let gP : Euc 2 → Euc 2 := fun z => sphereUPlus ⟨f z, hmem z⟩
    let gM : Euc 2 → Euc 2 := fun z => sphereUMinus ⟨f z, hmem z⟩
    have hgM_cd : ContDiffAt ℝ ∞ gM u₀ := by
      have hc : ∀ j : Fin 3, ContDiffAt ℝ ∞ (fun z => (f z) j) u₀ := fun j =>
        (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.contDiffAt.comp u₀ hcd
      have hd : (1 : ℝ) - (f u₀) 2 ≠ 0 := by linarith
      exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.contDiffAt.comp u₀
        (contDiffAt_pi.mpr fun i => by fin_cases i; exact (hc 0).div (contDiffAt_const.sub (hc 2)) hd
                                       exact ((hc 1).div (contDiffAt_const.sub (hc 2)) hd).neg)
    have hgM_ne : gM u₀ ≠ 0 := by
      intro h0
      have hsq := sphereS2_norm_sq_coords ⟨f u₀, hmem u₀⟩
      have hp : (1 : ℝ) - (f u₀) 2 ≠ 0 := by linarith
      have f0 := (div_eq_zero_iff.mp (congrFun (congrArg WithLp.ofLp h0) 0)).resolve_right hp
      have f1 := (div_eq_zero_iff.mp (neg_eq_zero.mp (congrFun (congrArg WithLp.ofLp h0) 1))).resolve_right hp
      nlinarith
    have hev : gP =ᶠ[𝓝 u₀] sphereEqTransitionStep2 ∘ gM := by
      have h1 : ∀ᶠ z in 𝓝 u₀, -1 < (f z) 2 ∧ (f z) 2 < 1 :=
        ((PiLp.continuous_apply 2 _ 2).continuousAt.comp hcd.continuousAt).eventually
          (isOpen_Ioo.mem_nhds ⟨hgt, hlt⟩)
      filter_upwards [h1] with z ⟨hz1, hz2⟩
      have hsq := sphereS2_norm_sq_coords ⟨f z, hmem z⟩
      have hp1 : 0 < 1 + (f z) 2 := by linarith
      have hm1 : 0 < 1 - (f z) 2 := by linarith
      have hnorm_m : ‖gM z‖ ^ 2 = (1 + (f z) 2) / (1 - (f z) 2) := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp only [gM, sphereUMinus, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one,
          Real.norm_eq_abs, sq_abs, neg_sq]
        field_simp [hm1.ne']; nlinarith
      ext i; fin_cases i
      · change (f z) 0 / (1 + (f z) 2) = ((f z) 0 / (1 - (f z) 2)) / ‖gM z‖ ^ 2
        rw [hnorm_m]; field_simp [hp1.ne', hm1.ne']
      · change (f z) 1 / (1 + (f z) 2) = -((-((f z) 1 / (1 - (f z) 2))) / ‖gM z‖ ^ 2)
        rw [neg_div, neg_neg, hnorm_m]; field_simp [hp1.ne', hm1.ne']
    change 0 < LinearMap.det (fderiv ℝ gP u₀).toLinearMap
    rw [hev.fderiv_eq, fderiv_comp u₀ ((hT_cd_of hgM_ne).differentiableAt (by simp))
      (hgM_cd.differentiableAt (by simp))]
    change 0 < LinearMap.det ((fderiv ℝ sphereEqTransitionStep2 (gM u₀)).toLinearMap.comp
      (fderiv ℝ gM u₀).toLinearMap)
    rw [LinearMap.det_comp]
    exact mul_pos (det_fderiv_sphereEqTransition_pos_step2 hgM_ne) hpos
  have hmem_fn : ∀ u, φ_ext (sphereLocalParam4D w u) ∈ SphereS2 := fun u => by
    rw [heq ⟨sphereLocalParam4D w u, sphereLocalParam4D_mem_sphere w u⟩]; exact (φ_h _).2
  have hcd_fn : ContDiffAt ℝ ∞ (fun u => φ_ext (sphereLocalParam4D w u)) (sphereLocalCoord4D w) :=
    (hcont.contDiffAt (isOpen_ne.mem_nhds (sphereLocalParam4D_ne_zero w _))).comp _
      (contDiff_sphereLocalParam4D w).contDiffAt
  have hmem_P : ∀ z, φ_ext (sphereS2HemispherePlus z) ∈ SphereS2 := fun z => by
    rw [heq ⟨sphereS2HemispherePlus z, sphereS2HemispherePlus_mem_sphere z⟩]; exact (φ_h _).2
  have hmem_M : ∀ z, φ_ext (sphereS2HemisphereMinusOriented z) ∈ SphereS2 := fun z => by
    rw [heq ⟨sphereS2HemisphereMinusOriented z, sphereS2HemisphereMinusOriented_mem_sphere z⟩]; exact (φ_h _).2
  have hw2_le : -1 ≤ w.1 2 ∧ w.1 2 ≤ 1 := by
    have hsq := sphereS2_norm_sq_coords w
    constructor <;> nlinarith [sq_nonneg (w.1 0), sq_nonneg (w.1 1)]
  have hy2_le : -1 ≤ y.1 2 ∧ y.1 2 ≤ 1 := by
    have hsq := sphereS2_norm_sq_coords y
    constructor <;> nlinarith [sq_nonneg (y.1 0), sq_nonneg (y.1 1)]
  by_cases hw : 0 ≤ w.1 2
  · by_cases hy : 0 ≤ y.1 2
    · have h1 : (fun u => sphereLocalInv4D y (φ_ext (sphereLocalParam4D w u))) =
          fun z => sphereUPlus ⟨φ_ext (sphereS2HemispherePlus z), hmem_P z⟩ := by
        funext z; simp [sphereLocalInv4D, sphereLocalParam4D, sphereUPlus, hw, hy]
      rw [h1]
      exact hplus (sphereLocalCoord4D w) (by
        have : sphereS2HemispherePlus (sphereLocalCoord4D w) = w.1 := by
          simpa [sphereLocalParam4D, hw] using sphereLocalParam4D_apply_coord w
        rw [this, heq w]; linarith)
    · push Not at hy
      have h1 : (fun u => sphereLocalInv4D y (φ_ext (sphereLocalParam4D w u))) =
          fun z => sphereUMinus ⟨φ_ext (sphereLocalParam4D w z), hmem_fn z⟩ := by
        funext z; simp [sphereLocalInv4D, sphereUMinus, not_le.mpr hy]
      rw [h1]
      by_cases hy_gt : -1 < y.1 2
      · apply hswitch_PM hmem_fn hcd_fn (by rwa [hval]) (by rw [hval]; linarith)
        have h2 : (fun z => sphereUPlus ⟨φ_ext (sphereLocalParam4D w z), hmem_fn z⟩) =
            fun z => sphereUPlus ⟨φ_ext (sphereS2HemispherePlus z), hmem_P z⟩ := by
          funext z; simp [sphereLocalParam4D, hw]
        rw [h2]
        exact hplus (sphereLocalCoord4D w) (by
          have : sphereS2HemispherePlus (sphereLocalCoord4D w) = w.1 := by
            simpa [sphereLocalParam4D, hw] using sphereLocalParam4D_apply_coord w
          rw [this, heq w]; exact hy_gt)
      · have hy_eq : y.1 2 = -1 := le_antisymm (not_lt.mp hy_gt) hy2_le.1
        have hw_lt1 : w.1 2 < 1 := lt_of_le_of_ne hw2_le.2 (fun h1 => by linarith [hno_NS w h1])
        have hu_ne : sphereLocalCoord4D w ≠ 0 := by
          intro h0
          have h1 : sphereS2HemispherePlus (sphereLocalCoord4D w) = w.1 := by
            simpa [sphereLocalParam4D, hw] using sphereLocalParam4D_apply_coord w
          rw [h0] at h1
          have h2 : (sphereS2HemispherePlus 0) 2 = 1 := by simp [sphereS2HemispherePlus, stereoDenom]
          rw [h1] at h2; linarith
        have hev_src : (fun z => sphereUMinus ⟨φ_ext (sphereLocalParam4D w z), hmem_fn z⟩) =ᶠ[𝓝 (sphereLocalCoord4D w)]
            (fun z => sphereUMinus ⟨φ_ext (sphereS2HemisphereMinusOriented z), hmem_M z⟩) ∘ sphereEqTransitionStep2 := by
          filter_upwards [isOpen_ne.mem_nhds hu_ne] with z hz
          have htr : sphereS2HemisphereMinusOriented (sphereEqTransitionStep2 z) = sphereS2HemispherePlus z := by
            have hnorm : ‖z‖ ^ 2 ≠ 0 := by
              intro h0; exact hz (norm_eq_zero.mp (sq_eq_zero_iff.mp h0))
            have hq : sphereS2HemispherePlus z ∈ SphereS2 := sphereS2HemispherePlus_mem_sphere z
            have hz2_lt : (sphereS2HemispherePlus z) 2 < 1 := by
              change (1 - z 0 ^ 2 - z 1 ^ 2) / (1 + z 0 ^ 2 + z 1 ^ 2) < 1
              have hd : 0 < 1 + z 0 ^ 2 + z 1 ^ 2 := by positivity
              rw [div_lt_one hd]
              have hpos : 0 < z 0 ^ 2 + z 1 ^ 2 := by
                have hsq : ‖z‖ ^ 2 = z 0 ^ 2 + z 1 ^ 2 := by
                  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp
                exact lt_of_le_of_ne (by positivity) (hsq ▸ hnorm).symm
              linarith
            have hz2_gt : -1 < (sphereS2HemispherePlus z) 2 := by
              change -1 < (1 - z 0 ^ 2 - z 1 ^ 2) / (1 + z 0 ^ 2 + z 1 ^ 2)
              have hd : 0 < 1 + z 0 ^ 2 + z 1 ^ 2 := by positivity
              rw [lt_div_iff₀ hd]; linarith
            have heq_tr := sphereEqTransitionStep2_coord (y := ⟨sphereS2HemispherePlus z, hq⟩) hz2_lt hz2_gt
            rw [sphereUPlus_sphereS2HemispherePlus] at heq_tr
            rw [heq_tr]
            exact sphereS2HemisphereMinusOriented_uMinus hz2_lt
          change sphereUMinus ⟨φ_ext (sphereLocalParam4D w z), _⟩ =
            sphereUMinus ⟨φ_ext (sphereS2HemisphereMinusOriented (sphereEqTransitionStep2 z)), _⟩
          simp only [sphereLocalParam4D, hw, ↓reduceIte, htr]
        have hM_cd : ContDiffAt ℝ ∞
            (fun z => sphereUMinus ⟨φ_ext (sphereS2HemisphereMinusOriented z), hmem_M z⟩)
            (sphereEqTransitionStep2 (sphereLocalCoord4D w)) := by
          have htr_pt : sphereS2HemisphereMinusOriented (sphereEqTransitionStep2 (sphereLocalCoord4D w)) = w.1 := by
            have h1 : sphereUPlus w = sphereLocalCoord4D w := by
              simp [sphereUPlus, sphereLocalCoord4D, hw]
            rw [← h1, sphereEqTransitionStep2_coord hw_lt1 (by linarith)]
            exact sphereS2HemisphereMinusOriented_uMinus hw_lt1
          have hf_cd : ContDiffAt ℝ ∞ (fun z => φ_ext (sphereS2HemisphereMinusOriented z))
              (sphereEqTransitionStep2 (sphereLocalCoord4D w)) :=
            (hcont.contDiffAt (isOpen_ne.mem_nhds (by
              rw [htr_pt]; exact (mem_annularSphereDomain_of_sphere w 0).1))).comp _
              contDiff_sphereS2HemisphereMinusOriented.contDiffAt
          have hc : ∀ j : Fin 3, ContDiffAt ℝ ∞ (fun z => (φ_ext (sphereS2HemisphereMinusOriented z)) j) _ :=
            fun j => (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.contDiffAt.comp _ hf_cd
          have hd : (1 : ℝ) - (φ_ext (sphereS2HemisphereMinusOriented (sphereEqTransitionStep2 (sphereLocalCoord4D w)))) 2 ≠ 0 := by
            rw [htr_pt, heq w]; linarith
          exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.contDiffAt.comp _
            (contDiffAt_pi.mpr fun i => by fin_cases i; exact (hc 0).div (contDiffAt_const.sub (hc 2)) hd
                                           exact ((hc 1).div (contDiffAt_const.sub (hc 2)) hd).neg)
        rw [hev_src.fderiv_eq, fderiv_comp (sphereLocalCoord4D w) (hM_cd.differentiableAt (by simp))
          ((hT_cd_of hu_ne).differentiableAt (by simp))]
        change 0 < LinearMap.det ((fderiv ℝ (fun z => sphereUMinus ⟨φ_ext (sphereS2HemisphereMinusOriented z), hmem_M z⟩)
            (sphereEqTransitionStep2 (sphereLocalCoord4D w))).toLinearMap.comp
          (fderiv ℝ sphereEqTransitionStep2 (sphereLocalCoord4D w)).toLinearMap)
        rw [LinearMap.det_comp]
        refine mul_pos (hminus (sphereEqTransitionStep2 (sphereLocalCoord4D w)) ?_)
          (det_fderiv_sphereEqTransition_pos_step2 hu_ne)
        have h1 : sphereUPlus w = sphereLocalCoord4D w := by simp [sphereUPlus, sphereLocalCoord4D, hw]
        rw [← h1, sphereEqTransitionStep2_coord hw_lt1 (by linarith), sphereS2HemisphereMinusOriented_uMinus hw_lt1, heq w]
        linarith
  · push Not at hw
    by_cases hy : 0 ≤ y.1 2
    · have h1 : (fun u => sphereLocalInv4D y (φ_ext (sphereLocalParam4D w u))) =
          fun z => sphereUPlus ⟨φ_ext (sphereLocalParam4D w z), hmem_fn z⟩ := by
        funext z; simp [sphereLocalInv4D, sphereUPlus, hy]
      rw [h1]
      by_cases hy_lt : y.1 2 < 1
      · apply hswitch_MP hmem_fn hcd_fn (by rw [hval]; linarith) (by rwa [hval])
        have h2 : (fun z => sphereUMinus ⟨φ_ext (sphereLocalParam4D w z), hmem_fn z⟩) =
            fun z => sphereUMinus ⟨φ_ext (sphereS2HemisphereMinusOriented z), hmem_M z⟩ := by
          funext z; simp [sphereLocalParam4D, not_le.mpr hw]
        rw [h2]
        exact hminus (sphereLocalCoord4D w) (by
          have : sphereS2HemisphereMinusOriented (sphereLocalCoord4D w) = w.1 := by
            simpa [sphereLocalParam4D, not_le.mpr hw] using sphereLocalParam4D_apply_coord w
          rw [this, heq w]; exact hy_lt)
      · have hy_eq : y.1 2 = 1 := le_antisymm hy2_le.2 (not_lt.mp hy_lt)
        have hw_gt : -1 < w.1 2 := lt_of_le_of_ne hw2_le.1 (fun h1 => by linarith [hno_SN w h1.symm])
        have hu_ne : sphereLocalCoord4D w ≠ 0 := by
          intro h0
          have h1 : sphereS2HemisphereMinusOriented (sphereLocalCoord4D w) = w.1 := by
            simpa [sphereLocalParam4D, not_le.mpr hw] using sphereLocalParam4D_apply_coord w
          rw [h0] at h1
          have h2 : (sphereS2HemisphereMinusOriented 0) 2 = -1 := by
            simp [sphereS2HemisphereMinusOriented, sphereS2HemisphereMinus, stereoDenom]
          rw [h1] at h2; linarith
        have hev_src : (fun z => sphereUPlus ⟨φ_ext (sphereLocalParam4D w z), hmem_fn z⟩) =ᶠ[𝓝 (sphereLocalCoord4D w)]
            (fun z => sphereUPlus ⟨φ_ext (sphereS2HemispherePlus z), hmem_P z⟩) ∘ sphereEqTransitionStep2 := by
          filter_upwards [isOpen_ne.mem_nhds hu_ne] with z hz
          have htr : sphereS2HemispherePlus (sphereEqTransitionStep2 z) = sphereS2HemisphereMinusOriented z := by
            have hnorm : ‖z‖ ^ 2 ≠ 0 := fun h0 => hz (norm_eq_zero.mp (sq_eq_zero_iff.mp h0))
            have hpos : 0 < z 0 ^ 2 + z 1 ^ 2 := by
              have hsq : ‖z‖ ^ 2 = z 0 ^ 2 + z 1 ^ 2 := by
                rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp
              exact lt_of_le_of_ne (by positivity) (hsq ▸ hnorm).symm
            have hden : 0 < 1 + z 0 ^ 2 + z 1 ^ 2 := by positivity
            have hsq_z : ‖z‖ ^ 2 = z 0 ^ 2 + z 1 ^ 2 := by
              rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp
            have hst : stereoDenom (sphereEqTransitionStep2 z) = (1 + z 0 ^ 2 + z 1 ^ 2) / (z 0 ^ 2 + z 1 ^ 2) := by
              simp only [stereoDenom, sphereEqTransitionStep2, hsq_z, WithLp.ofLp_toLp,
                Matrix.cons_val_zero, Matrix.cons_val_one, neg_sq]
              field_simp [hpos.ne']; ring
            ext i; match i with
            | 0 =>
              simp only [sphereS2HemispherePlus, hst]
              simp only [sphereS2HemisphereMinusOriented, sphereS2HemisphereMinus, sphereEqTransitionStep2,
                hsq_z, stereoDenom, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one, neg_sq]
              field_simp [hpos.ne', hden.ne']
            | 1 =>
              simp only [sphereS2HemispherePlus, hst]
              simp only [sphereS2HemisphereMinusOriented, sphereS2HemisphereMinus, sphereEqTransitionStep2,
                hsq_z, stereoDenom, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one, neg_sq]
              field_simp [hpos.ne', hden.ne']
            | 2 =>
              simp only [sphereS2HemispherePlus, hst]
              simp only [sphereS2HemisphereMinusOriented, sphereS2HemisphereMinus, sphereEqTransitionStep2,
                hsq_z, stereoDenom, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one,
                Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, neg_sq]
              field_simp [hpos.ne', hden.ne']; ring
          change sphereUPlus ⟨φ_ext (sphereLocalParam4D w z), _⟩ =
            sphereUPlus ⟨φ_ext (sphereS2HemispherePlus (sphereEqTransitionStep2 z)), _⟩
          simp only [sphereLocalParam4D, not_le.mpr hw, ↓reduceIte, htr]
        have htr_pt : sphereS2HemispherePlus (sphereEqTransitionStep2 (sphereLocalCoord4D w)) = w.1 := by
          have h1 : sphereS2HemisphereMinusOriented (sphereLocalCoord4D w) = w.1 := by
            simpa [sphereLocalParam4D, not_le.mpr hw] using sphereLocalParam4D_apply_coord w
          have hsq_z : ‖sphereLocalCoord4D w‖ ^ 2 = (sphereLocalCoord4D w) 0 ^ 2 + (sphereLocalCoord4D w) 1 ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp
          have hpos : 0 < (sphereLocalCoord4D w) 0 ^ 2 + (sphereLocalCoord4D w) 1 ^ 2 := by
            by_contra hle; push Not at hle
            exact hu_ne (by
              ext i; fin_cases i
              · change (sphereLocalCoord4D w) 0 = 0
                nlinarith [sq_nonneg ((sphereLocalCoord4D w) 0), sq_nonneg ((sphereLocalCoord4D w) 1)]
              · change (sphereLocalCoord4D w) 1 = 0
                nlinarith [sq_nonneg ((sphereLocalCoord4D w) 0), sq_nonneg ((sphereLocalCoord4D w) 1)])
          have hden : 0 < 1 + (sphereLocalCoord4D w) 0 ^ 2 + (sphereLocalCoord4D w) 1 ^ 2 := by positivity
          have hst : stereoDenom (sphereEqTransitionStep2 (sphereLocalCoord4D w)) =
              (1 + (sphereLocalCoord4D w) 0 ^ 2 + (sphereLocalCoord4D w) 1 ^ 2) /
                ((sphereLocalCoord4D w) 0 ^ 2 + (sphereLocalCoord4D w) 1 ^ 2) := by
            simp only [stereoDenom, sphereEqTransitionStep2, hsq_z, WithLp.ofLp_toLp,
              Matrix.cons_val_zero, Matrix.cons_val_one, neg_sq]
            field_simp [hpos.ne']; ring
          rw [← h1]; ext i; match i with
          | 0 =>
            simp only [sphereS2HemispherePlus, hst]
            simp only [sphereS2HemisphereMinusOriented, sphereS2HemisphereMinus, sphereEqTransitionStep2,
              hsq_z, stereoDenom, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one, neg_sq]
            field_simp [hpos.ne', hden.ne']
          | 1 =>
            simp only [sphereS2HemispherePlus, hst]
            simp only [sphereS2HemisphereMinusOriented, sphereS2HemisphereMinus, sphereEqTransitionStep2,
              hsq_z, stereoDenom, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one, neg_sq]
            field_simp [hpos.ne', hden.ne']
          | 2 =>
            simp only [sphereS2HemispherePlus, hst]
            simp only [sphereS2HemisphereMinusOriented, sphereS2HemisphereMinus, sphereEqTransitionStep2,
              hsq_z, stereoDenom, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one,
              Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, neg_sq]
            field_simp [hpos.ne', hden.ne']; ring
        have hP_cd : ContDiffAt ℝ ∞
            (fun z => sphereUPlus ⟨φ_ext (sphereS2HemispherePlus z), hmem_P z⟩)
            (sphereEqTransitionStep2 (sphereLocalCoord4D w)) := by
          have hf_cd : ContDiffAt ℝ ∞ (fun z => φ_ext (sphereS2HemispherePlus z))
              (sphereEqTransitionStep2 (sphereLocalCoord4D w)) :=
            (hcont.contDiffAt (isOpen_ne.mem_nhds (by
              rw [htr_pt]; exact (mem_annularSphereDomain_of_sphere w 0).1))).comp _
              contDiff_sphereS2HemispherePlus.contDiffAt
          have hc : ∀ j : Fin 3, ContDiffAt ℝ ∞ (fun z => (φ_ext (sphereS2HemispherePlus z)) j) _ :=
            fun j => (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.contDiffAt.comp _ hf_cd
          have hd : (1 : ℝ) + (φ_ext (sphereS2HemispherePlus (sphereEqTransitionStep2 (sphereLocalCoord4D w)))) 2 ≠ 0 := by
            rw [htr_pt, heq w]; linarith
          exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.contDiffAt.comp _
            (contDiffAt_pi.mpr fun i => by fin_cases i; exact (hc 0).div (contDiffAt_const.add (hc 2)) hd
                                           exact (hc 1).div (contDiffAt_const.add (hc 2)) hd)
        rw [hev_src.fderiv_eq, fderiv_comp (sphereLocalCoord4D w) (hP_cd.differentiableAt (by simp))
          ((hT_cd_of hu_ne).differentiableAt (by simp))]
        change 0 < LinearMap.det ((fderiv ℝ (fun z => sphereUPlus ⟨φ_ext (sphereS2HemispherePlus z), hmem_P z⟩)
            (sphereEqTransitionStep2 (sphereLocalCoord4D w))).toLinearMap.comp
          (fderiv ℝ sphereEqTransitionStep2 (sphereLocalCoord4D w)).toLinearMap)
        rw [LinearMap.det_comp]
        refine mul_pos (hplus (sphereEqTransitionStep2 (sphereLocalCoord4D w)) ?_)
          (det_fderiv_sphereEqTransition_pos_step2 hu_ne)
        rw [htr_pt, heq w]; linarith
    · push Not at hy
      have h1 : (fun u => sphereLocalInv4D y (φ_ext (sphereLocalParam4D w u))) =
          fun z => sphereUMinus ⟨φ_ext (sphereS2HemisphereMinusOriented z), hmem_M z⟩ := by
        funext z; simp [sphereLocalInv4D, sphereLocalParam4D, sphereUMinus, not_le.mpr hw, not_le.mpr hy]
      rw [h1]
      exact hminus (sphereLocalCoord4D w) (by
        have : sphereS2HemisphereMinusOriented (sphereLocalCoord4D w) = w.1 := by
          simpa [sphereLocalParam4D, not_le.mpr hw] using sphereLocalParam4D_apply_coord w
        rw [this, heq w]; linarith)

/-- `SO(3)` rotation around the `z`-axis by angle `α`: `(x₀, x₁, x₂) ↦ (c x₀ - s x₁, s x₀ + c x₁, x₂)`. -/
def rotZ3CLE (α : ℝ) : Euc 3 ≃L[ℝ] Euc 3 :=
  ({ toFun := fun x => WithLp.toLp 2 ![Real.cos α * x 0 - Real.sin α * x 1,
      Real.sin α * x 0 + Real.cos α * x 1, x 2]
     invFun := fun x => WithLp.toLp 2 ![Real.cos α * x 0 + Real.sin α * x 1,
      -Real.sin α * x 0 + Real.cos α * x 1, x 2]
     left_inv := fun x => by
       have hcs := Real.cos_sq_add_sin_sq α
       ext i; fin_cases i
       · change Real.cos α * (Real.cos α * x 0 - Real.sin α * x 1) +
             Real.sin α * (Real.sin α * x 0 + Real.cos α * x 1) = x 0
         linear_combination x 0 * hcs
       · change -Real.sin α * (Real.cos α * x 0 - Real.sin α * x 1) +
             Real.cos α * (Real.sin α * x 0 + Real.cos α * x 1) = x 1
         linear_combination x 1 * hcs
       · rfl
     right_inv := fun x => by
       have hcs := Real.cos_sq_add_sin_sq α
       ext i; fin_cases i
       · change Real.cos α * (Real.cos α * x 0 + Real.sin α * x 1) -
             Real.sin α * (-Real.sin α * x 0 + Real.cos α * x 1) = x 0
         linear_combination x 0 * hcs
       · change Real.sin α * (Real.cos α * x 0 + Real.sin α * x 1) +
             Real.cos α * (-Real.sin α * x 0 + Real.cos α * x 1) = x 1
         linear_combination x 1 * hcs
       · rfl
     map_add' := fun a b => by ext i; fin_cases i <;> simp <;> ring
     map_smul' := fun c a => by ext i; fin_cases i <;> simp <;> ring } :
    Euc 3 ≃ₗ[ℝ] Euc 3).toContinuousLinearEquiv

@[simp] lemma rotZ3CLE_apply_0 (α : ℝ) (x : Euc 3) :
    (rotZ3CLE α x) 0 = Real.cos α * x 0 - Real.sin α * x 1 := rfl
@[simp] lemma rotZ3CLE_apply_1 (α : ℝ) (x : Euc 3) :
    (rotZ3CLE α x) 1 = Real.sin α * x 0 + Real.cos α * x 1 := rfl
@[simp] lemma rotZ3CLE_apply_2 (α : ℝ) (x : Euc 3) :
    (rotZ3CLE α x) 2 = x 2 := rfl

lemma rotZ3CLE_norm (α : ℝ) (x : Euc 3) : ‖rotZ3CLE α x‖ = ‖x‖ := by
  have hcs := Real.cos_sq_add_sin_sq α
  have hsq : ‖rotZ3CLE α x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Fin.sum_univ_three]
    simp only [Real.norm_eq_abs, sq_abs, rotZ3CLE_apply_0, rotZ3CLE_apply_1, rotZ3CLE_apply_2]
    linear_combination (x 0 ^ 2 + x 1 ^ 2) * hcs
  nlinarith [norm_nonneg (rotZ3CLE α x), norm_nonneg x]

def rotZS2 (α : ℝ) : OrientationPreservingS2Diffeo where
  toHomeo :=
    { toFun := fun w => ⟨rotZ3CLE α w.1, by
        rw [mem_sphereS2_iff_norm_eq_one, rotZ3CLE_norm]; exact mem_sphere_zero_iff_norm.mp w.2⟩
      invFun := fun w => ⟨(rotZ3CLE α).symm w.1, by
        have h := rotZ3CLE_norm α ((rotZ3CLE α).symm w.1)
        rw [(rotZ3CLE α).apply_symm_apply] at h
        rw [mem_sphereS2_iff_norm_eq_one, ← h]; exact mem_sphere_zero_iff_norm.mp w.2⟩
      left_inv := fun w => Subtype.ext ((rotZ3CLE α).symm_apply_apply w.1)
      right_inv := fun w => Subtype.ext ((rotZ3CLE α).apply_symm_apply w.1)
      continuous_toFun := by apply Continuous.subtype_mk; exact (rotZ3CLE α).continuous.comp continuous_subtype_val
      continuous_invFun := by apply Continuous.subtype_mk; exact (rotZ3CLE α).symm.continuous.comp continuous_subtype_val }
  extFun := rotZ3CLE α
  extInv := (rotZ3CLE α).symm
  contDiffOn_extFun := (rotZ3CLE α).contDiff.contDiffOn
  contDiffOn_extInv := (rotZ3CLE α).symm.contDiff.contDiffOn
  maps_ne_zero := fun x hx h0 => hx ((rotZ3CLE α).injective (by rw [h0, map_zero]))
  inv_maps_ne_zero := fun x hx h0 => hx ((rotZ3CLE α).symm.injective (by rw [h0, map_zero]))
  extFun_eq := fun _ => rfl
  extInv_eq := fun _ => rfl
  det_pos := det_pos_of_hemisphere_charts (rotZ3CLE α).contDiff.contDiffOn (fun _ => rfl)
    (fun w hw => by change w.1 2 > -1; linarith)
    (fun w hw => by change w.1 2 < 1; linarith)
    (fun u _ => by
      have hmem : ∀ z : Euc 2, rotZ3CLE α (sphereS2HemispherePlus z) ∈ SphereS2 := fun z => by
        rw [mem_sphereS2_iff_norm_eq_one, rotZ3CLE_norm]
        exact mem_sphere_zero_iff_norm.mp (sphereS2HemispherePlus_mem_sphere z)
      have hfun : (fun z : Euc 2 => sphereUPlus ⟨rotZ3CLE α (sphereS2HemispherePlus z), hmem z⟩) =
          rot2CLEStep2 α := by
        funext z
        have hd : 0 < 1 + z 0 ^ 2 + z 1 ^ 2 := by positivity
        have h1z : 1 + (1 - z 0 ^ 2 - z 1 ^ 2) / (1 + z 0 ^ 2 + z 1 ^ 2) = 2 / (1 + z 0 ^ 2 + z 1 ^ 2) := by
          field_simp [hd.ne']; ring
        ext i; match i with
        | 0 =>
          simp only [sphereUPlus, rotZ3CLE_apply_0, rotZ3CLE_apply_2, rot2CLEStep2_apply_0,
            sphereS2HemispherePlus, stereoDenom, WithLp.ofLp_toLp, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
          rw [h1z]; field_simp [hd.ne']
        | 1 =>
          simp only [sphereUPlus, rotZ3CLE_apply_1, rotZ3CLE_apply_2, rot2CLEStep2_apply_1,
            sphereS2HemispherePlus, stereoDenom, WithLp.ofLp_toLp, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
          rw [h1z]; field_simp [hd.ne']
      rw [hfun, (rot2CLEStep2 α).hasFDerivAt.fderiv]
      let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
      rw [← LinearMap.det_toMatrix b, Matrix.det_fin_two]
      have h00 : LinearMap.toMatrix b b (rot2CLEStep2 α : Euc 2 →L[ℝ] Euc 2).toLinearMap 0 0 = Real.cos α := by
        dsimp only [b]; rw [toMatrix_basisFun_apply_step2]; simp [EuclideanSpace.single]
      have h01 : LinearMap.toMatrix b b (rot2CLEStep2 α : Euc 2 →L[ℝ] Euc 2).toLinearMap 0 1 = -Real.sin α := by
        dsimp only [b]; rw [toMatrix_basisFun_apply_step2]; simp [EuclideanSpace.single]
      have h10 : LinearMap.toMatrix b b (rot2CLEStep2 α : Euc 2 →L[ℝ] Euc 2).toLinearMap 1 0 = Real.sin α := by
        dsimp only [b]; rw [toMatrix_basisFun_apply_step2]; simp [EuclideanSpace.single]
      have h11 : LinearMap.toMatrix b b (rot2CLEStep2 α : Euc 2 →L[ℝ] Euc 2).toLinearMap 1 1 = Real.cos α := by
        dsimp only [b]; rw [toMatrix_basisFun_apply_step2]; simp [EuclideanSpace.single]
      rw [h00, h01, h10, h11]; nlinarith [Real.cos_sq_add_sin_sq α])
    (fun u _ => by
      have hmem : ∀ z : Euc 2, rotZ3CLE α (sphereS2HemisphereMinusOriented z) ∈ SphereS2 := fun z => by
        rw [mem_sphereS2_iff_norm_eq_one, rotZ3CLE_norm]
        exact mem_sphere_zero_iff_norm.mp (sphereS2HemisphereMinusOriented_mem_sphere z)
      have hfun : (fun z : Euc 2 => sphereUMinus ⟨rotZ3CLE α (sphereS2HemisphereMinusOriented z), hmem z⟩) =
          rot2CLEStep2 (-α) := by
        funext z
        have hd : 0 < 1 + z 0 ^ 2 + z 1 ^ 2 := by positivity
        have h1z : 1 - (z 0 ^ 2 + z 1 ^ 2 - 1) / (1 + z 0 ^ 2 + z 1 ^ 2) = 2 / (1 + z 0 ^ 2 + z 1 ^ 2) := by
          field_simp [hd.ne']; ring
        ext i; match i with
        | 0 =>
          simp only [sphereUMinus, rotZ3CLE_apply_0, rotZ3CLE_apply_2, rot2CLEStep2_apply_0,
            sphereS2HemisphereMinusOriented, sphereS2HemisphereMinus, stereoDenom,
            WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
            Matrix.head_cons, Matrix.tail_cons, Real.cos_neg, Real.sin_neg, neg_sq]
          rw [h1z]; field_simp [hd.ne']
        | 1 =>
          simp only [sphereUMinus, rotZ3CLE_apply_1, rotZ3CLE_apply_2, rot2CLEStep2_apply_1,
            sphereS2HemisphereMinusOriented, sphereS2HemisphereMinus, stereoDenom,
            WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
            Matrix.head_cons, Matrix.tail_cons, Real.cos_neg, Real.sin_neg, neg_sq]
          rw [h1z]; field_simp [hd.ne']; ring
      rw [hfun, (rot2CLEStep2 (-α)).hasFDerivAt.fderiv]
      let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
      rw [← LinearMap.det_toMatrix b, Matrix.det_fin_two]
      have h00 : LinearMap.toMatrix b b (rot2CLEStep2 (-α) : Euc 2 →L[ℝ] Euc 2).toLinearMap 0 0 = Real.cos (-α) := by
        dsimp only [b]; rw [toMatrix_basisFun_apply_step2]; simp [EuclideanSpace.single]
      have h01 : LinearMap.toMatrix b b (rot2CLEStep2 (-α) : Euc 2 →L[ℝ] Euc 2).toLinearMap 0 1 = -Real.sin (-α) := by
        dsimp only [b]; rw [toMatrix_basisFun_apply_step2]; simp [EuclideanSpace.single]
      have h10 : LinearMap.toMatrix b b (rot2CLEStep2 (-α) : Euc 2 →L[ℝ] Euc 2).toLinearMap 1 0 = Real.sin (-α) := by
        dsimp only [b]; rw [toMatrix_basisFun_apply_step2]; simp [EuclideanSpace.single]
      have h11 : LinearMap.toMatrix b b (rot2CLEStep2 (-α) : Euc 2 →L[ℝ] Euc 2).toLinearMap 1 1 = Real.cos (-α) := by
        dsimp only [b]; rw [toMatrix_basisFun_apply_step2]; simp [EuclideanSpace.single]
      rw [h00, h01, h10, h11]; nlinarith [Real.cos_sq_add_sin_sq (-α)])

/-- `SO(3)` rotation in the `(x₀, x₂)` plane by angle `β`:
`(x₀, x₁, x₂) ↦ (c x₀ + s x₂, x₁, -s x₀ + c x₂)`. -/
def rotY3CLE (β : ℝ) : Euc 3 ≃L[ℝ] Euc 3 :=
  ({ toFun := fun x => WithLp.toLp 2 ![Real.cos β * x 0 + Real.sin β * x 2, x 1,
      -Real.sin β * x 0 + Real.cos β * x 2]
     invFun := fun x => WithLp.toLp 2 ![Real.cos β * x 0 - Real.sin β * x 2, x 1,
      Real.sin β * x 0 + Real.cos β * x 2]
     left_inv := fun x => by
       have hcs := Real.cos_sq_add_sin_sq β
       ext i; fin_cases i
       · change Real.cos β * (Real.cos β * x 0 + Real.sin β * x 2) -
             Real.sin β * (-Real.sin β * x 0 + Real.cos β * x 2) = x 0
         linear_combination x 0 * hcs
       · rfl
       · change Real.sin β * (Real.cos β * x 0 + Real.sin β * x 2) +
             Real.cos β * (-Real.sin β * x 0 + Real.cos β * x 2) = x 2
         linear_combination x 2 * hcs
     right_inv := fun x => by
       have hcs := Real.cos_sq_add_sin_sq β
       ext i; fin_cases i
       · change Real.cos β * (Real.cos β * x 0 - Real.sin β * x 2) +
             Real.sin β * (Real.sin β * x 0 + Real.cos β * x 2) = x 0
         linear_combination x 0 * hcs
       · rfl
       · change -Real.sin β * (Real.cos β * x 0 - Real.sin β * x 2) +
             Real.cos β * (Real.sin β * x 0 + Real.cos β * x 2) = x 2
         linear_combination x 2 * hcs
     map_add' := fun a b => by ext i; fin_cases i <;> simp <;> ring
     map_smul' := fun c a => by ext i; fin_cases i <;> simp <;> ring } :
    Euc 3 ≃ₗ[ℝ] Euc 3).toContinuousLinearEquiv

@[simp] lemma rotY3CLE_apply_0 (β : ℝ) (x : Euc 3) :
    (rotY3CLE β x) 0 = Real.cos β * x 0 + Real.sin β * x 2 := rfl
@[simp] lemma rotY3CLE_apply_1 (β : ℝ) (x : Euc 3) :
    (rotY3CLE β x) 1 = x 1 := rfl
@[simp] lemma rotY3CLE_apply_2 (β : ℝ) (x : Euc 3) :
    (rotY3CLE β x) 2 = -Real.sin β * x 0 + Real.cos β * x 2 := rfl

lemma rotY3CLE_norm (β : ℝ) (x : Euc 3) : ‖rotY3CLE β x‖ = ‖x‖ := by
  have hcs := Real.cos_sq_add_sin_sq β
  have hsq : ‖rotY3CLE β x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Fin.sum_univ_three]
    simp only [Real.norm_eq_abs, sq_abs, rotY3CLE_apply_0, rotY3CLE_apply_1, rotY3CLE_apply_2]
    linear_combination (x 0 ^ 2 + x 2 ^ 2) * hcs
  nlinarith [norm_nonneg (rotY3CLE β x), norm_nonneg x]

/-- Cauchy-Riemann determinant lemma for real Möbius map `z ↦ (c z + s) / (-s z + c)` (`c² + s² = 1`). -/
private lemma det_fderiv_mobiusSO2_pos {c s : ℝ} (hcs : c ^ 2 + s ^ 2 = 1)
    {u : Euc 2} (hden : (-s * u 0 + c) ^ 2 + (s * u 1) ^ 2 ≠ 0) :
    0 < LinearMap.det (fderiv ℝ (fun z : Euc 2 =>
      let D := (-s * z 0 + c) ^ 2 + (s * z 1) ^ 2
      WithLp.toLp 2 ![((c * z 0 + s) * (-s * z 0 + c) - s * c * z 1 ^ 2) / D, z 1 / D]) u).toLinearMap := by
  let D : ℝ := (-s * u 0 + c) ^ 2 + (s * u 1) ^ 2
  have hD_pos : 0 < D := lt_of_le_of_ne (by positivity) hden.symm
  -- Note `f(z) = (c z + s) / (-s z + c)` has complex derivative `1 / (-s z + c)²`!
  -- Real/imag parts of `1 / (-s (x + i y) + c)²`:
  -- Let `p = -s u₀ + c`, `q = -s u₁`, so `D = p² + q²`, `(p + i q)² = (p² - q²) + i (2 p q)`,
  -- `1 / (p + i q)² = ((p² - q²) - i (2 p q)) / D²`!
  let p : ℝ := -s * u 0 + c
  let q : ℝ := -s * u 1
  let A : ℝ := (p ^ 2 - q ^ 2) / D ^ 2
  let B : ℝ := (2 * p * q) / D ^ 2
  have hD_eq : D = p ^ 2 + q ^ 2 := by dsimp only [D, p, q]; ring
  let L : Euc 2 →L[ℝ] Euc 2 := LinearMap.toContinuousLinearMap
    { toFun := fun v => WithLp.toLp 2 ![A * v 0 + B * v 1, (-B) * v 0 + A * v 1]
      map_add' := fun a b => by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun k a => by ext i; fin_cases i <;> simp <;> ring }
  have hp0 : HasFDerivAt (fun z : Euc 2 => z 0) (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) u :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt
  have hp1 : HasFDerivAt (fun z : Euc 2 => z 1) (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) u :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt
  have hD_fd : HasFDerivAt (fun z : Euc 2 => (-s * z 0 + c) ^ 2 + (s * z 1) ^ 2)
      ((-2 * s * p) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
       (2 * s ^ 2 * u 1) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) u := by
    have h1 : HasFDerivAt (fun z : Euc 2 => -s * z 0 + c)
        ((-s) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) u := by
      simpa using (hp0.const_mul (-s)).add_const c
    have h1sq : HasFDerivAt (fun z : Euc 2 => (-s * z 0 + c) ^ 2)
        ((-2 * s * p) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) u :=
      (h1.pow 2).congr_fderiv (by ext v; simp [p]; ring)
    have h2 : HasFDerivAt (fun z : Euc 2 => (s * z 1) ^ 2)
        ((2 * s ^ 2 * u 1) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) u :=
      ((hp1.const_mul s).pow 2).congr_fderiv (by ext v; simp; ring)
    exact h1sq.add h2
  have hnum0_fd : HasFDerivAt (fun z : Euc 2 => (c * z 0 + s) * (-s * z 0 + c) - s * c * z 1 ^ 2)
      ((c * p - s * (c * u 0 + s)) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
       (-2 * s * c * u 1) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) u := by
    have h1 : HasFDerivAt (fun z : Euc 2 => c * z 0 + s) (c • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) u := by
      simpa using (hp0.const_mul c).add_const s
    have h2 : HasFDerivAt (fun z : Euc 2 => -s * z 0 + c) ((-s) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) u := by
      simpa using (hp0.const_mul (-s)).add_const c
    have h12 : HasFDerivAt (fun z : Euc 2 => (c * z 0 + s) * (-s * z 0 + c))
        ((c * p - s * (c * u 0 + s)) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) u :=
      (h1.mul h2).congr_fderiv (by ext v; simp [p]; ring)
    have h3 : HasFDerivAt (fun z : Euc 2 => s * c * z 1 ^ 2)
        ((2 * s * c * u 1) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) u :=
      ((hp1.pow 2).const_mul (s * c)).congr_fderiv (by ext v; simp; ring)
    exact (h12.sub h3).congr_fderiv (by ext v; simp; ring)
  have hf0 : HasFDerivAt (fun z : Euc 2 =>
      ((c * z 0 + s) * (-s * z 0 + c) - s * c * z 1 ^ 2) / ((-s * z 0 + c) ^ 2 + (s * z 1) ^ 2))
      (A • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) + B • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) u := by
    refine (hasFDerivAt_div_step2 hnum0_fd hD_fd hden).congr_fderiv ?_
    ext v
    simp only [add_apply, sub_apply, smul_apply, proj_apply_step2, smul_eq_mul, A, B]
    have halg : D * ((c * p - s * (c * u 0 + s)) * v 0 + -2 * s * c * u 1 * v 1) -
        ((c * u 0 + s) * (-s * u 0 + c) - s * c * u 1 ^ 2) *
          (-2 * s * p * v 0 + 2 * s ^ 2 * u 1 * v 1) =
        ((p ^ 2 - q ^ 2) * v 0 + 2 * p * q * v 1) := by
      dsimp only [D, p, q]
      linear_combination (((-s * u 0 + c) ^ 2 - (-s * u 1) ^ 2) * v 0 +
          2 * (-s * u 0 + c) * (-s * u 1) * v 1) * hcs
    change (D ^ 2)⁻¹ * (D * ((c * p - s * (c * u 0 + s)) * v 0 + -2 * s * c * u 1 * v 1) -
        ((c * u 0 + s) * (-s * u 0 + c) - s * c * u 1 ^ 2) *
          (-2 * s * p * v 0 + 2 * s ^ 2 * u 1 * v 1)) = _
    rw [halg]; field_simp [hD_pos.ne']
  have hf1 : HasFDerivAt (fun z : Euc 2 => z 1 / ((-s * z 0 + c) ^ 2 + (s * z 1) ^ 2))
      ((-B) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) + A • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) u := by
    refine (hasFDerivAt_div_step2 hp1 hD_fd hden).congr_fderiv ?_
    ext v
    simp only [add_apply, sub_apply, smul_apply, proj_apply_step2, smul_eq_mul, A, B]
    have halg : D * v 1 - u 1 * (-2 * s * p * v 0 + 2 * s ^ 2 * u 1 * v 1) =
        -(2 * p * q) * v 0 + (p ^ 2 - q ^ 2) * v 1 := by
      dsimp only [D, p, q]; ring
    change (D ^ 2)⁻¹ * (D * v 1 - u 1 * (-2 * s * p * v 0 + 2 * s ^ 2 * u 1 * v 1)) = _
    rw [halg]; field_simp [hD_pos.ne']
  have htot : HasFDerivAt (fun z : Euc 2 =>
      let D := (-s * z 0 + c) ^ 2 + (s * z 1) ^ 2
      WithLp.toLp 2 ![((c * z 0 + s) * (-s * z 0 + c) - s * c * z 1 ^ 2) / D, z 1 / D]) L u := by
    have hpi : HasFDerivAt (fun z : Euc 2 => fun i : Fin 2 =>
        ![((c * z 0 + s) * (-s * z 0 + c) - s * c * z 1 ^ 2) / ((-s * z 0 + c) ^ 2 + (s * z 1) ^ 2),
          z 1 / ((-s * z 0 + c) ^ 2 + (s * z 1) ^ 2)] i)
        (ContinuousLinearMap.pi fun i => match i with
          | 0 => A • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) + B • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)
          | 1 => (-B) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) + A • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) u :=
      hasFDerivAt_pi.mpr fun i => by fin_cases i; exact hf0; exact hf1
    exact ((EuclideanSpace.equiv (Fin 2) ℝ).symm.hasFDerivAt.comp u hpi).congr_fderiv (by
      ext v i; fin_cases i <;> simp [L])
  rw [htot.fderiv]
  let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  rw [← LinearMap.det_toMatrix b, Matrix.det_fin_two]
  have h00 : LinearMap.toMatrix b b L.toLinearMap 0 0 = A := by
    dsimp only [b]; rw [toMatrix_basisFun_apply_step2]; simp [L, EuclideanSpace.single]
  have h01 : LinearMap.toMatrix b b L.toLinearMap 0 1 = B := by
    dsimp only [b]; rw [toMatrix_basisFun_apply_step2]; simp [L, EuclideanSpace.single]
  have h10 : LinearMap.toMatrix b b L.toLinearMap 1 0 = -B := by
    dsimp only [b]; rw [toMatrix_basisFun_apply_step2]; simp [L, EuclideanSpace.single]
  have h11 : LinearMap.toMatrix b b L.toLinearMap 1 1 = A := by
    dsimp only [b]; rw [toMatrix_basisFun_apply_step2]; simp [L, EuclideanSpace.single]
  rw [h00, h01, h10, h11]
  have hpos : A * A - B * (-B) = 1 / D ^ 2 := by
    dsimp only [A, B]; rw [hD_eq]; field_simp [hD_eq ▸ hD_pos.ne']; ring
  rw [hpos]; positivity

/-- Small `rotY3CLE β` (`|β| ≤ π / 2`, so `cos β ≥ 0`) as an `OrientationPreservingS2Diffeo`. -/
def rotYS2Small (β : ℝ) (hcos : 0 ≤ Real.cos β) : OrientationPreservingS2Diffeo where
  toHomeo :=
    { toFun := fun w => ⟨rotY3CLE β w.1, by
        rw [mem_sphereS2_iff_norm_eq_one, rotY3CLE_norm]; exact mem_sphere_zero_iff_norm.mp w.2⟩
      invFun := fun w => ⟨(rotY3CLE β).symm w.1, by
        have h := rotY3CLE_norm β ((rotY3CLE β).symm w.1)
        rw [(rotY3CLE β).apply_symm_apply] at h
        rw [mem_sphereS2_iff_norm_eq_one, ← h]; exact mem_sphere_zero_iff_norm.mp w.2⟩
      left_inv := fun w => Subtype.ext ((rotY3CLE β).symm_apply_apply w.1)
      right_inv := fun w => Subtype.ext ((rotY3CLE β).apply_symm_apply w.1)
      continuous_toFun := by apply Continuous.subtype_mk; exact (rotY3CLE β).continuous.comp continuous_subtype_val
      continuous_invFun := by apply Continuous.subtype_mk; exact (rotY3CLE β).symm.continuous.comp continuous_subtype_val }
  extFun := rotY3CLE β
  extInv := (rotY3CLE β).symm
  contDiffOn_extFun := (rotY3CLE β).contDiff.contDiffOn
  contDiffOn_extInv := (rotY3CLE β).symm.contDiff.contDiffOn
  maps_ne_zero := fun x hx h0 => hx ((rotY3CLE β).injective (by rw [h0, map_zero]))
  inv_maps_ne_zero := fun x hx h0 => hx ((rotY3CLE β).symm.injective (by rw [h0, map_zero]))
  extFun_eq := fun _ => rfl
  extInv_eq := fun _ => rfl
  det_pos := det_pos_of_hemisphere_charts (rotY3CLE β).contDiff.contDiffOn (fun _ => rfl)
    (fun w hw => by
      have hsq := sphereS2_norm_sq_coords w
      have hw0 : w.1 0 = 0 := by nlinarith [sq_nonneg (w.1 0), sq_nonneg (w.1 1)]
      change -Real.sin β * w.1 0 + Real.cos β * w.1 2 > -1
      rw [hw0, hw]; linarith)
    (fun w hw => by
      have hsq := sphereS2_norm_sq_coords w
      have hw0 : w.1 0 = 0 := by nlinarith [sq_nonneg (w.1 0), sq_nonneg (w.1 1)]
      change -Real.sin β * w.1 0 + Real.cos β * w.1 2 < 1
      rw [hw0, hw]; linarith)
    (fun u hu => by
      let c := Real.cos (β / 2)
      let s := Real.sin (β / 2)
      have hcs : c ^ 2 + s ^ 2 = 1 := Real.cos_sq_add_sin_sq (β / 2)
      have hcos2 : Real.cos β = c ^ 2 - s ^ 2 := by
        have h := Real.cos_two_mul (β / 2); rw [show 2 * (β / 2) = β by ring] at h
        nlinarith [h, hcs]
      have hsin2 : Real.sin β = 2 * s * c := by
        have h := Real.sin_two_mul (β / 2); rw [show 2 * (β / 2) = β by ring] at h; linarith
      have hden_eq : ∀ z : Euc 2,
          1 + (rotY3CLE β (sphereS2HemispherePlus z)) 2 =
            2 * ((-s * z 0 + c) ^ 2 + (s * z 1) ^ 2) / (1 + z 0 ^ 2 + z 1 ^ 2) := fun z => by
        have hd : 0 < 1 + z 0 ^ 2 + z 1 ^ 2 := by positivity
        change 1 + (-Real.sin β * (2 * z 0 / (1 + z 0 ^ 2 + z 1 ^ 2)) +
          Real.cos β * ((1 - z 0 ^ 2 - z 1 ^ 2) / (1 + z 0 ^ 2 + z 1 ^ 2))) = _
        rw [hcos2, hsin2]; field_simp [hd.ne']; linear_combination -(1 + z 0 ^ 2 + z 1 ^ 2) * hcs
      have hden_ne : (-s * u 0 + c) ^ 2 + (s * u 1) ^ 2 ≠ 0 := by
        intro h0
        have h1 := hden_eq u; rw [h0] at h1; simp only [mul_zero, zero_div] at h1; linarith
      have hmem : ∀ z : Euc 2, rotY3CLE β (sphereS2HemispherePlus z) ∈ SphereS2 := fun z => by
        rw [mem_sphereS2_iff_norm_eq_one, rotY3CLE_norm]
        exact mem_sphere_zero_iff_norm.mp (sphereS2HemispherePlus_mem_sphere z)
      have hev : (fun z : Euc 2 => sphereUPlus ⟨rotY3CLE β (sphereS2HemispherePlus z), hmem z⟩) =ᶠ[𝓝 u]
          (fun z : Euc 2 =>
            let D := (-s * z 0 + c) ^ 2 + (s * z 1) ^ 2
            WithLp.toLp 2 ![((c * z 0 + s) * (-s * z 0 + c) - s * c * z 1 ^ 2) / D, z 1 / D]) := by
        have hopen : IsOpen {z : Euc 2 | (-s * z 0 + c) ^ 2 + (s * z 1) ^ 2 ≠ 0} :=
          isOpen_ne.preimage (by fun_prop)
        filter_upwards [hopen.mem_nhds hden_ne] with z hz
        have hd : 0 < 1 + z 0 ^ 2 + z 1 ^ 2 := by positivity
        ext i; match i with
        | 0 =>
          change (Real.cos β * (2 * z 0 / (1 + z 0 ^ 2 + z 1 ^ 2)) +
              Real.sin β * ((1 - z 0 ^ 2 - z 1 ^ 2) / (1 + z 0 ^ 2 + z 1 ^ 2))) /
              (1 + (rotY3CLE β (sphereS2HemispherePlus z)) 2) =
            ((c * z 0 + s) * (-s * z 0 + c) - s * c * z 1 ^ 2) / ((-s * z 0 + c) ^ 2 + (s * z 1) ^ 2)
          rw [hden_eq z, hcos2, hsin2]
          field_simp [hd.ne', hz]; ring
        | 1 =>
          change (2 * z 1 / (1 + z 0 ^ 2 + z 1 ^ 2)) /
              (1 + (rotY3CLE β (sphereS2HemispherePlus z)) 2) =
            z 1 / ((-s * z 0 + c) ^ 2 + (s * z 1) ^ 2)
          rw [hden_eq z]
          field_simp [hd.ne', hz]
      rw [hev.fderiv_eq]
      exact det_fderiv_mobiusSO2_pos hcs hden_ne)
    (fun u hu => by
      let c := Real.cos (β / 2)
      let s := Real.sin (β / 2)
      have hcs : c ^ 2 + s ^ 2 = 1 := Real.cos_sq_add_sin_sq (β / 2)
      have hcos2 : Real.cos β = c ^ 2 - s ^ 2 := by
        have h := Real.cos_two_mul (β / 2); rw [show 2 * (β / 2) = β by ring] at h
        nlinarith [h, hcs]
      have hsin2 : Real.sin β = 2 * s * c := by
        have h := Real.sin_two_mul (β / 2); rw [show 2 * (β / 2) = β by ring] at h; linarith
      have hden_eq : ∀ z : Euc 2,
          1 - (rotY3CLE β (sphereS2HemisphereMinusOriented z)) 2 =
            2 * ((-(-s) * z 0 + c) ^ 2 + ((-s) * z 1) ^ 2) / (1 + z 0 ^ 2 + z 1 ^ 2) := fun z => by
        have hd : 0 < 1 + z 0 ^ 2 + z 1 ^ 2 := by positivity
        change 1 - (-Real.sin β * (2 * z 0 / (1 + z 0 ^ 2 + (-z 1) ^ 2)) +
          Real.cos β * ((z 0 ^ 2 + (-z 1) ^ 2 - 1) / (1 + z 0 ^ 2 + (-z 1) ^ 2))) = _
        rw [neg_sq, hcos2, hsin2]; field_simp [hd.ne']; linear_combination -(1 + z 0 ^ 2 + z 1 ^ 2) * hcs
      have hden_ne : (-(-s) * u 0 + c) ^ 2 + ((-s) * u 1) ^ 2 ≠ 0 := by
        intro h0
        have h1 := hden_eq u; rw [h0] at h1; simp only [mul_zero, zero_div] at h1; linarith
      have hmem : ∀ z : Euc 2, rotY3CLE β (sphereS2HemisphereMinusOriented z) ∈ SphereS2 := fun z => by
        rw [mem_sphereS2_iff_norm_eq_one, rotY3CLE_norm]
        exact mem_sphere_zero_iff_norm.mp (sphereS2HemisphereMinusOriented_mem_sphere z)
      have hev : (fun z : Euc 2 => sphereUMinus ⟨rotY3CLE β (sphereS2HemisphereMinusOriented z), hmem z⟩) =ᶠ[𝓝 u]
          (fun z : Euc 2 =>
            let D := (-(-s) * z 0 + c) ^ 2 + ((-s) * z 1) ^ 2
            WithLp.toLp 2 ![((c * z 0 + (-s)) * (-(-s) * z 0 + c) - (-s) * c * z 1 ^ 2) / D, z 1 / D]) := by
        have hopen : IsOpen {z : Euc 2 | (-(-s) * z 0 + c) ^ 2 + ((-s) * z 1) ^ 2 ≠ 0} :=
          isOpen_ne.preimage (by fun_prop)
        filter_upwards [hopen.mem_nhds hden_ne] with z hz
        have hd : 0 < 1 + z 0 ^ 2 + z 1 ^ 2 := by positivity
        ext i; match i with
        | 0 =>
          change (Real.cos β * (2 * z 0 / (1 + z 0 ^ 2 + (-z 1) ^ 2)) +
              Real.sin β * ((z 0 ^ 2 + (-z 1) ^ 2 - 1) / (1 + z 0 ^ 2 + (-z 1) ^ 2))) /
              (1 - (rotY3CLE β (sphereS2HemisphereMinusOriented z)) 2) =
            ((c * z 0 + (-s)) * (-(-s) * z 0 + c) - (-s) * c * z 1 ^ 2) / ((-(-s) * z 0 + c) ^ 2 + ((-s) * z 1) ^ 2)
          rw [neg_sq, hden_eq z, hcos2, hsin2]
          field_simp [hd.ne', hz]; ring
        | 1 =>
          change -((2 * (-z 1) / (1 + z 0 ^ 2 + (-z 1) ^ 2)) /
              (1 - (rotY3CLE β (sphereS2HemisphereMinusOriented z)) 2)) =
            z 1 / ((-(-s) * z 0 + c) ^ 2 + ((-s) * z 1) ^ 2)
          rw [neg_sq, hden_eq z]
          field_simp [hd.ne', hz]
      rw [hev.fderiv_eq]
      exact det_fderiv_mobiusSO2_pos (by nlinarith) hden_ne)

/-- Arbitrary `rotY` rotation for `|β| ≤ π` by composing two half-angle `rotYS2Small (β / 2)`! -/
def rotYS2 (β : ℝ) (hβ : |β| ≤ Real.pi) : OrientationPreservingS2Diffeo :=
  have hcos : 0 ≤ Real.cos (β / 2) := by
    apply Real.cos_nonneg_of_mem_Icc
    have hab := abs_le.mp hβ
    exact ⟨by linarith, by linarith⟩
  (rotYS2Small (β / 2) hcos).comp (rotYS2Small (β / 2) hcos)

lemma rotYS2_apply (β : ℝ) (hβ : |β| ≤ Real.pi) (w : SphereS2) :
    ((rotYS2 β hβ).toHomeo w).1 = rotY3CLE β w.1 := by
  dsimp only [rotYS2, OrientationPreservingS2Diffeo.comp, rotYS2Small]
  change rotY3CLE (β / 2) (rotY3CLE (β / 2) w.1) = rotY3CLE β w.1
  have hcos2 : Real.cos β = Real.cos (β / 2) ^ 2 - Real.sin (β / 2) ^ 2 := by
    have h := Real.cos_two_mul (β / 2); rw [show 2 * (β / 2) = β by ring] at h
    nlinarith [h, Real.cos_sq_add_sin_sq (β / 2)]
  have hsin2 : Real.sin β = 2 * Real.sin (β / 2) * Real.cos (β / 2) := by
    have h := Real.sin_two_mul (β / 2); rw [show 2 * (β / 2) = β by ring] at h; linarith
  ext i; fin_cases i <;> simp [rotY3CLE, hcos2, hsin2] <;> ring

/-- Canonical south pole `(0, 0, -1) ∈ SphereS2`. -/
def southPoleS2Step2 : SphereS2 :=
  ⟨WithLp.toLp 2 ![(0 : ℝ), 0, -1], by
    rw [mem_sphereS2_iff_norm_eq_one, EuclideanSpace.norm_eq, Fin.sum_univ_three]; simp⟩

/-- **Any `q ∈ SphereS2` can be mapped to `northPoleS2` by an `OrientationPreservingS2Diffeo`!** -/
theorem exists_so3_map_to_northPole (q : SphereS2) :
    ∃ φ : OrientationPreservingS2Diffeo, φ.toHomeo q = northPoleS2 := by
  let z1 : ℂ := ⟨q.1 0, q.1 1⟩
  let α : ℝ := Complex.arg z1
  let q1 : SphereS2 := (rotZS2 (-α)).toHomeo q
  have hq1_1 : q1.1 1 = 0 := by
    dsimp only [q1, rotZS2]
    change Real.sin (-α) * q.1 0 + Real.cos (-α) * q.1 1 = 0
    rw [Real.sin_neg, Real.cos_neg]
    by_cases h0 : z1 = 0
    · have hx : q.1 0 = 0 := congrArg Complex.re h0
      have hy : q.1 1 = 0 := congrArg Complex.im h0
      rw [hx, hy]; ring
    · have hcos : Real.cos α = q.1 0 / ‖z1‖ := by simpa [α, z1] using Complex.cos_arg h0
      have hsin : Real.sin α = q.1 1 / ‖z1‖ := by simpa [α, z1] using Complex.sin_arg z1
      rw [hcos, hsin]; ring
  let z2 : ℂ := ⟨q1.1 2, q1.1 0⟩
  let β : ℝ := Complex.arg z2
  have hβ : |β| ≤ Real.pi := abs_le.mpr ⟨(Complex.neg_pi_lt_arg z2).le, Complex.arg_le_pi z2⟩
  have hβ' : |-β| ≤ Real.pi := by rwa [abs_neg]
  refine ⟨(rotYS2 (-β) hβ').comp (rotZS2 (-α)), ?_⟩
  apply Subtype.ext
  change ((rotYS2 (-β) hβ').toHomeo q1).1 = northPoleS2.1
  rw [rotYS2_apply]
  have hq1_sq : q1.1 0 ^ 2 + q1.1 2 ^ 2 = 1 := by
    have h := sphereS2_norm_sq_coords q1; rw [hq1_1] at h; linarith
  have hz2_norm : ‖z2‖ = 1 := by
    rw [Complex.norm_def, Complex.normSq_apply]
    have hsum : q1.1 2 * q1.1 2 + q1.1 0 * q1.1 0 = 1 := by nlinarith
    simpa [z2, hsum] using Real.sqrt_one
  have hz2_ne : z2 ≠ 0 := by intro h0; rw [h0, norm_zero] at hz2_norm; norm_num at hz2_norm
  have hcos : Real.cos β = q1.1 2 := by simpa [β, z2, hz2_norm] using Complex.cos_arg hz2_ne
  have hsin : Real.sin β = q1.1 0 := by simpa [β, z2, hz2_norm] using Complex.sin_arg z2
  ext i; fin_cases i
  · change Real.cos (-β) * q1.1 0 + Real.sin (-β) * q1.1 2 = 0
    rw [Real.cos_neg, Real.sin_neg, hcos, hsin]; ring
  · change q1.1 1 = 0; exact hq1_1
  · change -Real.sin (-β) * q1.1 0 + Real.cos (-β) * q1.1 2 = 1
    rw [Real.sin_neg, Real.cos_neg, hsin, hcos]; nlinarith

/-- **Any `q ∈ SphereS2` can be mapped to `southPoleS2Step2` by an `OrientationPreservingS2Diffeo`!** -/
theorem exists_so3_map_to_southPole (q : SphereS2) :
    ∃ φ : OrientationPreservingS2Diffeo, φ.toHomeo q = southPoleS2Step2 := by
  obtain ⟨φ₁, hφ₁⟩ := exists_so3_map_to_northPole q
  have hpi : |Real.pi| ≤ Real.pi := by simp [abs_of_pos Real.pi_pos]
  refine ⟨(rotYS2 Real.pi hpi).comp φ₁, ?_⟩
  apply Subtype.ext
  change ((rotYS2 Real.pi hpi).toHomeo (φ₁.toHomeo q)).1 = southPoleS2Step2.1
  rw [hφ₁, rotYS2_apply]
  ext i; fin_cases i <;> simp [rotY3CLE, northPoleS2, southPoleS2Step2]

/-- **Hyperbolic Möbius Scaling `mobiusZFun a` along the `z`-axis** (`|a| < 1`):
Maps `S² → S²` smoothly with `(w₂) ↦ (w₂ + a) / (1 + a w₂)`. -/
def mobiusZFun (a : ℝ) (x : Euc 3) : Euc 3 :=
  let q := ‖x‖⁻¹ • x
  let b := Real.sqrt (1 - a ^ 2)
  let d := 1 + a * q 2
  WithLp.toLp 2 ![b * q 0 / d, b * q 1 / d, (q 2 + a) / d]

private lemma mobiusZFun_of_norm_eq_one {a : ℝ} {x : Euc 3} (hx : ‖x‖ = 1) :
    mobiusZFun a x =
      let b := Real.sqrt (1 - a ^ 2)
      let d := 1 + a * x 2
      WithLp.toLp 2 ![b * x 0 / d, b * x 1 / d, (x 2 + a) / d] := by
  simp [mobiusZFun, hx]

lemma mobiusZFun_on_sphere {a : ℝ} (ha : |a| < 1) (w : SphereS2) :
    mobiusZFun a w.1 ∈ SphereS2 := by
  have hw1 : ‖w.1‖ = 1 := mem_sphere_zero_iff_norm.mp w.2
  have hsq := sphereS2_norm_sq_coords w
  have ha1 : -1 < a ∧ a < 1 := abs_lt.mp ha
  have hw2 : -1 ≤ w.1 2 ∧ w.1 2 ≤ 1 := ⟨by nlinarith [sq_nonneg (w.1 0), sq_nonneg (w.1 1)],
    by nlinarith [sq_nonneg (w.1 0), sq_nonneg (w.1 1)]⟩
  have hd : 0 < 1 + a * w.1 2 := one_add_mul_pos_of_abs_lt_one ha hw2
  have hb2 : Real.sqrt (1 - a ^ 2) ^ 2 = 1 - a ^ 2 := Real.sq_sqrt (by nlinarith)
  rw [mem_sphereS2_iff_norm_eq_one]
  have hnsq : ‖mobiusZFun a w.1‖ ^ 2 = 1 := by
    rw [mobiusZFun_of_norm_eq_one hw1, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp only [WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, Real.norm_eq_abs, sq_abs]
    field_simp [hd.ne']
    have h1 : w.1 0 ^ 2 + w.1 1 ^ 2 = 1 - w.1 2 ^ 2 := by linarith
    linear_combination (w.1 0 ^ 2 + w.1 1 ^ 2) * hb2 + (1 - a ^ 2) * h1
  nlinarith [norm_nonneg (mobiusZFun a w.1)]

lemma mobiusZFun_inv_on_sphere {a : ℝ} (ha : |a| < 1) (w : SphereS2) :
    mobiusZFun (-a) (mobiusZFun a w.1) = w.1 := by
  have hw1 : ‖w.1‖ = 1 := mem_sphere_zero_iff_norm.mp w.2
  have hm1 : ‖mobiusZFun a w.1‖ = 1 := mem_sphere_zero_iff_norm.mp (mobiusZFun_on_sphere ha w)
  have ha1 : -1 < a ∧ a < 1 := abs_lt.mp ha
  have hsq := sphereS2_norm_sq_coords w
  have hw2 : -1 ≤ w.1 2 ∧ w.1 2 ≤ 1 := ⟨by nlinarith [sq_nonneg (w.1 0), sq_nonneg (w.1 1)],
    by nlinarith [sq_nonneg (w.1 0), sq_nonneg (w.1 1)]⟩
  have hd : 0 < 1 + a * w.1 2 := one_add_mul_pos_of_abs_lt_one ha hw2
  have hb2 : Real.sqrt (1 - a ^ 2) ^ 2 = 1 - a ^ 2 := Real.sq_sqrt (by nlinarith)
  have h1a2 : (1 : ℝ) - a ^ 2 ≠ 0 := by nlinarith
  have hd2 : 1 + -a * ((w.1 2 + a) / (1 + a * w.1 2)) = (1 - a ^ 2) / (1 + a * w.1 2) := by
    field_simp [hd.ne']; ring
  rw [mobiusZFun_of_norm_eq_one hm1, mobiusZFun_of_norm_eq_one hw1]
  ext i; match i with
  | 0 =>
    simp only [neg_sq, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    rw [hd2]; field_simp [hd.ne', h1a2]; linear_combination w.1 0 * hb2
  | 1 =>
    simp only [neg_sq, WithLp.ofLp_toLp, Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    rw [hd2]; field_simp [hd.ne', h1a2]; linear_combination w.1 1 * hb2
  | 2 =>
    simp only [Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    have hd' : 1 + w.1 2 * a ≠ 0 := by linarith
    rw [hd2]; field_simp [hd.ne', hd', h1a2]; ring

lemma mobiusZFun_hemispherePlus {a : ℝ} (ha : |a| < 1) (u : Euc 2) :
    mobiusZFun a (sphereS2HemispherePlus u) =
      sphereS2HemispherePlus (Real.sqrt ((1 - a) / (1 + a)) • u) := by
  have ha1 : -1 < a ∧ a < 1 := abs_lt.mp ha
  have h1p : 0 < 1 + a := by linarith
  have h1m : 0 < 1 - a := by linarith
  set lam := Real.sqrt ((1 - a) / (1 + a))
  have hlam_sq : lam ^ 2 = (1 - a) / (1 + a) := Real.sq_sqrt (div_nonneg h1m.le h1p.le)
  have hb_eq : Real.sqrt (1 - a ^ 2) = (1 + a) * lam := by
    have h1 : 1 - a ^ 2 = (1 + a) ^ 2 * ((1 - a) / (1 + a)) := by field_simp [h1p.ne']; ring
    rw [h1, Real.sqrt_mul (sq_nonneg (1 + a)), Real.sqrt_sq h1p.le]
  have hnorm1 : ‖sphereS2HemispherePlus u‖ = 1 :=
    mem_sphere_zero_iff_norm.mp (sphereS2HemispherePlus_mem_sphere u)
  have hu_den : 0 < 1 + u 0 ^ 2 + u 1 ^ 2 := by positivity
  have hd_val : 1 + a * ((1 - u 0 ^ 2 - u 1 ^ 2) / (1 + u 0 ^ 2 + u 1 ^ 2)) =
      ((1 + a) + (1 - a) * (u 0 ^ 2 + u 1 ^ 2)) / (1 + u 0 ^ 2 + u 1 ^ 2) := by
    field_simp [hu_den.ne']; ring
  have hd_pos : 0 < (1 + a) + (1 - a) * (u 0 ^ 2 + u 1 ^ 2) := by positivity
  have hst_lam : stereoDenom (lam • u) = ((1 + a) + (1 - a) * (u 0 ^ 2 + u 1 ^ 2)) / (1 + a) := by
    simp only [stereoDenom, PiLp.smul_apply, smul_eq_mul, mul_pow, hlam_sq]
    field_simp [h1p.ne']; ring
  rw [mobiusZFun_of_norm_eq_one hnorm1]
  ext i; match i with
  | 0 =>
    simp only [sphereS2HemispherePlus, hst_lam]
    simp only [stereoDenom, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, PiLp.smul_apply, smul_eq_mul]
    rw [hd_val, hb_eq]
    field_simp [hu_den.ne', hd_pos.ne', h1p.ne']
  | 1 =>
    simp only [sphereS2HemispherePlus, hst_lam]
    simp only [stereoDenom, WithLp.ofLp_toLp, Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, PiLp.smul_apply, smul_eq_mul]
    rw [hd_val, hb_eq]
    field_simp [hu_den.ne', hd_pos.ne', h1p.ne']
  | 2 =>
    simp only [sphereS2HemispherePlus, hst_lam]
    simp only [stereoDenom, WithLp.ofLp_toLp, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
      PiLp.smul_apply, smul_eq_mul]
    rw [hd_val, mul_pow, mul_pow, hlam_sq]
    field_simp [hu_den.ne', hd_pos.ne', h1p.ne']; ring

lemma mobiusZFun_hemisphereMinus {a : ℝ} (ha : |a| < 1) (u : Euc 2) :
    mobiusZFun a (sphereS2HemisphereMinus u) =
      sphereS2HemisphereMinus (Real.sqrt ((1 + a) / (1 - a)) • u) := by
  have ha1 : -1 < a ∧ a < 1 := abs_lt.mp ha
  have h1p : 0 < 1 + a := by linarith
  have h1m : 0 < 1 - a := by linarith
  set lam := Real.sqrt ((1 + a) / (1 - a))
  have hlam_sq : lam ^ 2 = (1 + a) / (1 - a) := Real.sq_sqrt (div_nonneg h1p.le h1m.le)
  have hb_eq : Real.sqrt (1 - a ^ 2) = (1 - a) * lam := by
    have h1 : 1 - a ^ 2 = (1 - a) ^ 2 * ((1 + a) / (1 - a)) := by field_simp [h1m.ne']; ring
    rw [h1, Real.sqrt_mul (sq_nonneg (1 - a)), Real.sqrt_sq h1m.le]
  have hnorm1 : ‖sphereS2HemisphereMinus u‖ = 1 :=
    mem_sphere_zero_iff_norm.mp (sphereS2HemisphereMinus_mem_sphere u)
  have hu_den : 0 < 1 + u 0 ^ 2 + u 1 ^ 2 := by positivity
  have hd_val : 1 + a * ((u 0 ^ 2 + u 1 ^ 2 - 1) / (1 + u 0 ^ 2 + u 1 ^ 2)) =
      ((1 - a) + (1 + a) * (u 0 ^ 2 + u 1 ^ 2)) / (1 + u 0 ^ 2 + u 1 ^ 2) := by
    field_simp [hu_den.ne']; ring
  have hd_pos : 0 < (1 - a) + (1 + a) * (u 0 ^ 2 + u 1 ^ 2) := by positivity
  have hst_lam : stereoDenom (lam • u) = ((1 - a) + (1 + a) * (u 0 ^ 2 + u 1 ^ 2)) / (1 - a) := by
    simp only [stereoDenom, PiLp.smul_apply, smul_eq_mul, mul_pow, hlam_sq]
    field_simp [h1m.ne']; ring
  rw [mobiusZFun_of_norm_eq_one hnorm1]
  ext i; match i with
  | 0 =>
    simp only [sphereS2HemisphereMinus, hst_lam]
    simp only [stereoDenom, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, PiLp.smul_apply, smul_eq_mul]
    rw [hd_val, hb_eq]
    field_simp [hu_den.ne', hd_pos.ne', h1m.ne']
  | 1 =>
    simp only [sphereS2HemisphereMinus, hst_lam]
    simp only [stereoDenom, WithLp.ofLp_toLp, Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, PiLp.smul_apply, smul_eq_mul]
    rw [hd_val, hb_eq]
    field_simp [hu_den.ne', hd_pos.ne', h1m.ne']
  | 2 =>
    simp only [sphereS2HemisphereMinus, hst_lam]
    simp only [stereoDenom, WithLp.ofLp_toLp, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
      PiLp.smul_apply, smul_eq_mul]
    rw [hd_val, mul_pow, mul_pow, hlam_sq]
    field_simp [hu_den.ne', hd_pos.ne', h1m.ne']; ring

lemma contDiffOn_mobiusZFun {a : ℝ} (ha : |a| < 1) :
    ContDiffOn ℝ ∞ (mobiusZFun a) {x : Euc 3 | x ≠ 0} := by
  intro x hx
  have hnorm : ContDiffAt ℝ ∞ (fun y : Euc 3 => ‖y‖) x := contDiffAt_norm ℝ hx
  have hq : ContDiffAt ℝ ∞ (fun y : Euc 3 => ‖y‖⁻¹ • y) x :=
    ((contDiffAt_inv (𝕜 := ℝ) (norm_ne_zero_iff.mpr hx)).comp x hnorm).smul contDiffAt_id
  have hq_norm : ‖‖x‖⁻¹ • x‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (norm_pos_iff.mpr hx),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]
  have hq2_le : -1 ≤ (‖x‖⁻¹ • x) 2 ∧ (‖x‖⁻¹ • x) 2 ≤ 1 :=
    abs_le.mp (by simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le (‖x‖⁻¹ • x) (2 : Fin 3)).trans hq_norm.le)
  have hd_ne : (1 : ℝ) + a * (‖x‖⁻¹ • x) 2 ≠ 0 := (one_add_mul_pos_of_abs_lt_one ha hq2_le).ne'
  have hqc : ∀ j : Fin 3, ContDiffAt ℝ ∞ (fun y : Euc 3 => (‖y‖⁻¹ • y) j) x := fun j =>
    (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.contDiffAt.comp x hq
  have hd : ContDiffAt ℝ ∞ (fun y : Euc 3 => 1 + a * (‖y‖⁻¹ • y) 2) x :=
    contDiffAt_const.add (contDiffAt_const.mul (hqc 2))
  exact ((EuclideanSpace.equiv (Fin 3) ℝ).symm.contDiff.contDiffAt.comp x
    (contDiffAt_pi.mpr fun i => by
      fin_cases i
      · exact (contDiffAt_const.mul (hqc 0)).div hd hd_ne
      · exact (contDiffAt_const.mul (hqc 1)).div hd hd_ne
      · exact ((hqc 2).add contDiffAt_const).div hd hd_ne)).contDiffWithinAt

/-- Hyperbolic Möbius scaling `mobiusZS2 a ha : OrientationPreservingS2Diffeo` (`|a| < 1`). -/
def mobiusZS2 (a : ℝ) (ha : |a| < 1) : OrientationPreservingS2Diffeo where
  toHomeo :=
    { toFun := fun w => ⟨mobiusZFun a w.1, mobiusZFun_on_sphere ha w⟩
      invFun := fun w => ⟨mobiusZFun (-a) w.1, mobiusZFun_on_sphere (by rwa [abs_neg]) w⟩
      left_inv := fun w => Subtype.ext (mobiusZFun_inv_on_sphere ha w)
      right_inv := fun w => Subtype.ext (by
        simpa [neg_neg] using mobiusZFun_inv_on_sphere (a := -a) (by rwa [abs_neg]) w)
      continuous_toFun :=
        ((contDiffOn_mobiusZFun ha).continuousOn.comp_continuous continuous_subtype_val
          (fun w => (mem_annularSphereDomain_of_sphere w 0).1)).subtype_mk _
      continuous_invFun :=
        ((contDiffOn_mobiusZFun (a := -a) (by rwa [abs_neg])).continuousOn.comp_continuous continuous_subtype_val
          (fun w => (mem_annularSphereDomain_of_sphere w 0).1)).subtype_mk _ }
  extFun := mobiusZFun a
  extInv := mobiusZFun (-a)
  contDiffOn_extFun := contDiffOn_mobiusZFun ha
  contDiffOn_extInv := contDiffOn_mobiusZFun (by rwa [abs_neg])
  maps_ne_zero := fun x hx => by
    let w : SphereS2 := ⟨‖x‖⁻¹ • x, by
      rw [mem_sphereS2_iff_norm_eq_one, norm_smul, Real.norm_eq_abs, abs_inv,
        abs_of_pos (norm_pos_iff.mpr hx), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]⟩
    have hEq : mobiusZFun a x = mobiusZFun a w.1 := by
      simp [mobiusZFun, w, mem_sphere_zero_iff_norm.mp w.2]
    rw [hEq]; exact (mem_annularSphereDomain_of_sphere ⟨mobiusZFun a w.1, mobiusZFun_on_sphere ha w⟩ 0).1
  inv_maps_ne_zero := fun x hx => by
    let w : SphereS2 := ⟨‖x‖⁻¹ • x, by
      rw [mem_sphereS2_iff_norm_eq_one, norm_smul, Real.norm_eq_abs, abs_inv,
        abs_of_pos (norm_pos_iff.mpr hx), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]⟩
    have hEq : mobiusZFun (-a) x = mobiusZFun (-a) w.1 := by
      simp [mobiusZFun, w, mem_sphere_zero_iff_norm.mp w.2]
    rw [hEq]
    exact (mem_annularSphereDomain_of_sphere ⟨mobiusZFun (-a) w.1, mobiusZFun_on_sphere (by rwa [abs_neg]) w⟩ 0).1
  extFun_eq := fun _ => rfl
  extInv_eq := fun _ => rfl
  det_pos := det_pos_of_hemisphere_charts (contDiffOn_mobiusZFun ha) (fun _ => rfl)
    (fun w hw => by
      have ha1 := abs_lt.mp ha
      have hw1 : ‖w.1‖ = 1 := mem_sphere_zero_iff_norm.mp w.2
      change -1 < (mobiusZFun a w.1) 2
      rw [mobiusZFun_of_norm_eq_one hw1]
      change -1 < (w.1 2 + a) / (1 + a * w.1 2)
      rw [hw, lt_div_iff₀ (by linarith)]; linarith)
    (fun w hw => by
      have ha1 := abs_lt.mp ha
      have hw1 : ‖w.1‖ = 1 := mem_sphere_zero_iff_norm.mp w.2
      change (mobiusZFun a w.1) 2 < 1
      rw [mobiusZFun_of_norm_eq_one hw1]
      change (w.1 2 + a) / (1 + a * w.1 2) < 1
      rw [hw, div_lt_iff₀ (by linarith)]; linarith)
    (fun u _ => by
      let lam := Real.sqrt ((1 - a) / (1 + a))
      have ha1 := abs_lt.mp ha
      have hlam_pos : 0 < lam := Real.sqrt_pos.mpr (div_pos (by linarith) (by linarith))
      have hmem : ∀ z : Euc 2, mobiusZFun a (sphereS2HemispherePlus z) ∈ SphereS2 := fun z =>
        mobiusZFun_on_sphere ha ⟨sphereS2HemispherePlus z, sphereS2HemispherePlus_mem_sphere z⟩
      have hfun : (fun z : Euc 2 => sphereUPlus ⟨mobiusZFun a (sphereS2HemispherePlus z), hmem z⟩) =
          fun z => lam • z := by
        funext z
        simp only [mobiusZFun_hemispherePlus ha z]
        exact sphereUPlus_sphereS2HemispherePlus (lam • z)
      rw [hfun]
      have hfd : fderiv ℝ (fun z : Euc 2 => lam • z) u = lam • ContinuousLinearMap.id ℝ (Euc 2) :=
        (lam • ContinuousLinearMap.id ℝ (Euc 2)).hasFDerivAt.fderiv
      rw [hfd]
      change 0 < LinearMap.det (lam • (LinearMap.id : Euc 2 →ₗ[ℝ] Euc 2))
      rw [LinearMap.det_smul, LinearMap.det_id, mul_one]
      positivity)
    (fun u _ => by
      let lam := Real.sqrt ((1 + a) / (1 - a))
      have ha1 := abs_lt.mp ha
      have hlam_pos : 0 < lam := Real.sqrt_pos.mpr (div_pos (by linarith) (by linarith))
      have hmem : ∀ z : Euc 2, mobiusZFun a (sphereS2HemisphereMinusOriented z) ∈ SphereS2 := fun z =>
        mobiusZFun_on_sphere ha ⟨sphereS2HemisphereMinusOriented z, sphereS2HemisphereMinusOriented_mem_sphere z⟩
      have hfun : (fun z : Euc 2 => sphereUMinus ⟨mobiusZFun a (sphereS2HemisphereMinusOriented z), hmem z⟩) =
          fun z => lam • z := by
        funext z
        have h1 : mobiusZFun a (sphereS2HemisphereMinusOriented z) =
            sphereS2HemisphereMinusOriented (lam • z) := by
          change mobiusZFun a (sphereS2HemisphereMinus (WithLp.toLp 2 ![z 0, -z 1])) =
            sphereS2HemisphereMinus (WithLp.toLp 2 ![(lam • z) 0, -(lam • z) 1])
          rw [mobiusZFun_hemisphereMinus ha]
          congr 1; ext i; fin_cases i <;> simp [lam]
        simp only [h1]
        exact sphereUMinus_sphereS2HemisphereMinusOriented (lam • z)
      rw [hfun]
      have hfd : fderiv ℝ (fun z : Euc 2 => lam • z) u = lam • ContinuousLinearMap.id ℝ (Euc 2) :=
        (lam • ContinuousLinearMap.id ℝ (Euc 2)).hasFDerivAt.fderiv
      rw [hfd]
      change 0 < LinearMap.det (lam • (LinearMap.id : Euc 2 →ₗ[ℝ] Euc 2))
      rw [LinearMap.det_smul, LinearMap.det_id, mul_one]
      positivity)

/-- **Parabolic Möbius Shift `mobiusShiftFun a` on `S²`**:
In stereographic coordinates from `northPoleS2` (`sphereS2HemisphereMinus`), acts identically as
`u ↦ u + a` (fixing `northPoleS2`)! -/
def mobiusShiftFun (a : Euc 2) (x : Euc 3) : Euc 3 :=
  let q := ‖x‖⁻¹ • x
  let D := 2 + 2 * (a 0 * q 0 + a 1 * q 1) + (a 0 ^ 2 + a 1 ^ 2) * (1 - q 2)
  WithLp.toLp 2 ![2 * (q 0 + a 0 * (1 - q 2)) / D,
                  2 * (q 1 + a 1 * (1 - q 2)) / D,
                  (D - 2 * (1 - q 2)) / D]

lemma mobiusShiftDenom_pos (a : Euc 2) (w : SphereS2) :
    0 < 2 + 2 * (a 0 * w.1 0 + a 1 * w.1 1) + (a 0 ^ 2 + a 1 ^ 2) * (1 - w.1 2) := by
  have hsq := sphereS2_norm_sq_coords w
  have hw2 : -1 ≤ w.1 2 ∧ w.1 2 ≤ 1 := ⟨by nlinarith [sq_nonneg (w.1 0), sq_nonneg (w.1 1)],
    by nlinarith [sq_nonneg (w.1 0), sq_nonneg (w.1 1)]⟩
  by_cases h1 : w.1 2 = 1
  · have h0 : w.1 0 = 0 := by nlinarith [sq_nonneg (w.1 0), sq_nonneg (w.1 1)]
    have h1' : w.1 1 = 0 := by nlinarith [sq_nonneg (w.1 0), sq_nonneg (w.1 1)]
    rw [h0, h1', h1]; norm_num
  · have hpos : 0 < 1 - w.1 2 := lt_of_le_of_ne (by linarith) (fun h => h1 (by linarith))
    have hmul : (1 - w.1 2) * (2 + 2 * (a 0 * w.1 0 + a 1 * w.1 1) +
        (a 0 ^ 2 + a 1 ^ 2) * (1 - w.1 2)) =
        (1 - w.1 2) ^ 2 + (w.1 0 + a 0 * (1 - w.1 2)) ^ 2 + (w.1 1 + a 1 * (1 - w.1 2)) ^ 2 := by
      have : w.1 0 ^ 2 + w.1 1 ^ 2 = (1 - w.1 2) * (1 + w.1 2) := by nlinarith
      nlinarith
    have hpos_rhs : 0 < (1 - w.1 2) ^ 2 + (w.1 0 + a 0 * (1 - w.1 2)) ^ 2 +
        (w.1 1 + a 1 * (1 - w.1 2)) ^ 2 := by positivity
    nlinarith

private lemma mobiusShiftFun_of_norm_eq_one {a : Euc 2} {x : Euc 3} (hx : ‖x‖ = 1) :
    mobiusShiftFun a x =
      let D := 2 + 2 * (a 0 * x 0 + a 1 * x 1) + (a 0 ^ 2 + a 1 ^ 2) * (1 - x 2)
      WithLp.toLp 2 ![2 * (x 0 + a 0 * (1 - x 2)) / D,
                      2 * (x 1 + a 1 * (1 - x 2)) / D,
                      (D - 2 * (1 - x 2)) / D] := by
  simp [mobiusShiftFun, hx]

lemma mobiusShiftFun_on_sphere (a : Euc 2) (w : SphereS2) :
    mobiusShiftFun a w.1 ∈ SphereS2 := by
  have hw1 : ‖w.1‖ = 1 := mem_sphere_zero_iff_norm.mp w.2
  have hsq := sphereS2_norm_sq_coords w
  have hD := mobiusShiftDenom_pos a w
  rw [mem_sphereS2_iff_norm_eq_one]
  have hnsq : ‖mobiusShiftFun a w.1‖ ^ 2 = 1 := by
    rw [mobiusShiftFun_of_norm_eq_one hw1, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp only [WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, Real.norm_eq_abs, sq_abs]
    set D := 2 + 2 * (a 0 * w.1 0 + a 1 * w.1 1) + (a 0 ^ 2 + a 1 ^ 2) * (1 - w.1 2)
    have h1 : (w.1 0 + a 0 * (1 - w.1 2)) ^ 2 + (w.1 1 + a 1 * (1 - w.1 2)) ^ 2 =
        (1 - w.1 2) * (D - (1 - w.1 2)) := by
      dsimp only [D]; nlinarith
    field_simp [hD.ne']
    nlinarith
  nlinarith [norm_nonneg (mobiusShiftFun a w.1)]

lemma mobiusShiftFun_hemisphereMinus (a u : Euc 2) :
    mobiusShiftFun a (sphereS2HemisphereMinus u) = sphereS2HemisphereMinus (u + a) := by
  have hnorm1 : ‖sphereS2HemisphereMinus u‖ = 1 :=
    mem_sphere_zero_iff_norm.mp (sphereS2HemisphereMinus_mem_sphere u)
  have hu_den : 0 < 1 + u 0 ^ 2 + u 1 ^ 2 := by positivity
  have hua_den : 0 < 1 + (u 0 + a 0) ^ 2 + (u 1 + a 1) ^ 2 := by positivity
  have hD_val : 2 + 2 * (a 0 * (2 * u 0 / (1 + u 0 ^ 2 + u 1 ^ 2)) +
      a 1 * (2 * u 1 / (1 + u 0 ^ 2 + u 1 ^ 2))) +
      (a 0 ^ 2 + a 1 ^ 2) * (1 - (u 0 ^ 2 + u 1 ^ 2 - 1) / (1 + u 0 ^ 2 + u 1 ^ 2)) =
      2 * (1 + (u 0 + a 0) ^ 2 + (u 1 + a 1) ^ 2) / (1 + u 0 ^ 2 + u 1 ^ 2) := by
    field_simp [hu_den.ne']; ring
  rw [mobiusShiftFun_of_norm_eq_one hnorm1]
  ext i; match i with
  | 0 =>
    simp only [sphereS2HemisphereMinus, stereoDenom, WithLp.ofLp_toLp, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, PiLp.add_apply]
    rw [hD_val]; field_simp [hu_den.ne', hua_den.ne']; ring
  | 1 =>
    simp only [sphereS2HemisphereMinus, stereoDenom, WithLp.ofLp_toLp, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, PiLp.add_apply]
    rw [hD_val]; field_simp [hu_den.ne', hua_den.ne']; ring
  | 2 =>
    simp only [sphereS2HemisphereMinus, stereoDenom, WithLp.ofLp_toLp, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, PiLp.add_apply]
    rw [hD_val]; field_simp [hu_den.ne', hua_den.ne']; ring

lemma mobiusShiftFun_northPole (a : Euc 2) :
    mobiusShiftFun a northPoleS2.1 = northPoleS2.1 := by
  have h1 : ‖northPoleS2.1‖ = 1 := mem_sphere_zero_iff_norm.mp northPoleS2.2
  rw [mobiusShiftFun_of_norm_eq_one h1]
  ext i; match i with
  | 0 => simp [northPoleS2]
  | 1 => simp [northPoleS2]
  | 2 => simp [northPoleS2]

lemma mobiusShiftFun_inv_on_sphere (a : Euc 2) (w : SphereS2) :
    mobiusShiftFun (-a) (mobiusShiftFun a w.1) = w.1 := by
  by_cases hN : w.1 2 = 1
  · have hwN : w = northPoleS2 := by
      have hsq := sphereS2_norm_sq_coords w
      apply Subtype.ext; ext i; fin_cases i
      · change w.1 0 = 0; nlinarith [sq_nonneg (w.1 0), sq_nonneg (w.1 1)]
      · change w.1 1 = 0; nlinarith [sq_nonneg (w.1 0), sq_nonneg (w.1 1)]
      · exact hN
    rw [hwN, mobiusShiftFun_northPole, mobiusShiftFun_northPole]
  · have hlt : w.1 2 < 1 := lt_of_le_of_ne (by
      have hsq := sphereS2_norm_sq_coords w; nlinarith [sq_nonneg (w.1 0), sq_nonneg (w.1 1)]) hN
    let u : Euc 2 := WithLp.toLp 2 ![w.1 0 / (1 - w.1 2), w.1 1 / (1 - w.1 2)]
    have hu : sphereS2HemisphereMinus u = w.1 := by
      have h1 := sphereS2HemisphereMinusOriented_uMinus hlt
      convert h1 using 1
      simp [sphereS2HemisphereMinusOriented, sphereUMinus, u]
    rw [← hu, mobiusShiftFun_hemisphereMinus, mobiusShiftFun_hemisphereMinus, add_neg_cancel_right]

lemma contDiffOn_mobiusShiftFun (a : Euc 2) :
    ContDiffOn ℝ ∞ (mobiusShiftFun a) {x : Euc 3 | x ≠ 0} := by
  intro x hx
  have hnorm : ContDiffAt ℝ ∞ (fun y : Euc 3 => ‖y‖) x := contDiffAt_norm ℝ hx
  have hq : ContDiffAt ℝ ∞ (fun y : Euc 3 => ‖y‖⁻¹ • y) x :=
    ((contDiffAt_inv (𝕜 := ℝ) (norm_ne_zero_iff.mpr hx)).comp x hnorm).smul contDiffAt_id
  let w : SphereS2 := ⟨‖x‖⁻¹ • x, by
    rw [mem_sphereS2_iff_norm_eq_one, norm_smul, Real.norm_eq_abs, abs_inv,
      abs_of_pos (norm_pos_iff.mpr hx), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]⟩
  have hD_ne : 2 + 2 * (a 0 * (‖x‖⁻¹ • x) 0 + a 1 * (‖x‖⁻¹ • x) 1) +
      (a 0 ^ 2 + a 1 ^ 2) * (1 - (‖x‖⁻¹ • x) 2) ≠ 0 := (mobiusShiftDenom_pos a w).ne'
  have hqc : ∀ j : Fin 3, ContDiffAt ℝ ∞ (fun y : Euc 3 => (‖y‖⁻¹ • y) j) x := fun j =>
    (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.contDiffAt.comp x hq
  have hD : ContDiffAt ℝ ∞ (fun y : Euc 3 =>
      2 + 2 * (a 0 * (‖y‖⁻¹ • y) 0 + a 1 * (‖y‖⁻¹ • y) 1) +
      (a 0 ^ 2 + a 1 ^ 2) * (1 - (‖y‖⁻¹ • y) 2)) x :=
    (contDiffAt_const.add (contDiffAt_const.mul ((contDiffAt_const.mul (hqc 0)).add (contDiffAt_const.mul (hqc 1))))).add
      (contDiffAt_const.mul (contDiffAt_const.sub (hqc 2)))
  exact ((EuclideanSpace.equiv (Fin 3) ℝ).symm.contDiff.contDiffAt.comp x
    (contDiffAt_pi.mpr fun i => by
      fin_cases i
      · exact (contDiffAt_const.mul ((hqc 0).add (contDiffAt_const.mul (contDiffAt_const.sub (hqc 2))))).div hD hD_ne
      · exact (contDiffAt_const.mul ((hqc 1).add (contDiffAt_const.mul (contDiffAt_const.sub (hqc 2))))).div hD hD_ne
      · exact (hD.sub (contDiffAt_const.mul (contDiffAt_const.sub (hqc 2)))).div hD hD_ne)).contDiffWithinAt

set_option maxHeartbeats 800000 in
/-- Parabolic Möbius shift `mobiusShiftS2 a : OrientationPreservingS2Diffeo`. -/
def mobiusShiftS2 (a : Euc 2) : OrientationPreservingS2Diffeo where
  toHomeo :=
    { toFun := fun w => ⟨mobiusShiftFun a w.1, mobiusShiftFun_on_sphere a w⟩
      invFun := fun w => ⟨mobiusShiftFun (-a) w.1, mobiusShiftFun_on_sphere (-a) w⟩
      left_inv := fun w => Subtype.ext (mobiusShiftFun_inv_on_sphere a w)
      right_inv := fun w => Subtype.ext (by
        simpa [neg_neg] using mobiusShiftFun_inv_on_sphere (-a) w)
      continuous_toFun :=
        ((contDiffOn_mobiusShiftFun a).continuousOn.comp_continuous continuous_subtype_val
          (fun w => (mem_annularSphereDomain_of_sphere w 0).1)).subtype_mk _
      continuous_invFun :=
        ((contDiffOn_mobiusShiftFun (-a)).continuousOn.comp_continuous continuous_subtype_val
          (fun w => (mem_annularSphereDomain_of_sphere w 0).1)).subtype_mk _ }
  extFun := mobiusShiftFun a
  extInv := mobiusShiftFun (-a)
  contDiffOn_extFun := contDiffOn_mobiusShiftFun a
  contDiffOn_extInv := contDiffOn_mobiusShiftFun (-a)
  maps_ne_zero := fun x hx => by
    let w : SphereS2 := ⟨‖x‖⁻¹ • x, by
      rw [mem_sphereS2_iff_norm_eq_one, norm_smul, Real.norm_eq_abs, abs_inv,
        abs_of_pos (norm_pos_iff.mpr hx), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]⟩
    have hEq : mobiusShiftFun a x = mobiusShiftFun a w.1 := by
      simp [mobiusShiftFun, w, mem_sphere_zero_iff_norm.mp w.2]
    rw [hEq]; exact (mem_annularSphereDomain_of_sphere ⟨mobiusShiftFun a w.1, mobiusShiftFun_on_sphere a w⟩ 0).1
  inv_maps_ne_zero := fun x hx => by
    let w : SphereS2 := ⟨‖x‖⁻¹ • x, by
      rw [mem_sphereS2_iff_norm_eq_one, norm_smul, Real.norm_eq_abs, abs_inv,
        abs_of_pos (norm_pos_iff.mpr hx), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]⟩
    have hEq : mobiusShiftFun (-a) x = mobiusShiftFun (-a) w.1 := by
      simp [mobiusShiftFun, w, mem_sphere_zero_iff_norm.mp w.2]
    rw [hEq]; exact (mem_annularSphereDomain_of_sphere ⟨mobiusShiftFun (-a) w.1, mobiusShiftFun_on_sphere (-a) w⟩ 0).1
  extFun_eq := fun _ => rfl
  extInv_eq := fun _ => rfl
  det_pos := det_pos_of_hemisphere_charts (contDiffOn_mobiusShiftFun a) (fun _ => rfl)
    (fun w hw => by
      have hwN : w = northPoleS2 := by
        have hsq := sphereS2_norm_sq_coords w
        apply Subtype.ext; ext i; fin_cases i
        · change w.1 0 = 0; nlinarith [sq_nonneg (w.1 0), sq_nonneg (w.1 1)]
        · change w.1 1 = 0; nlinarith [sq_nonneg (w.1 0), sq_nonneg (w.1 1)]
        · exact hw
      change (mobiusShiftFun a w.1) 2 > -1
      rw [hwN, mobiusShiftFun_northPole]; norm_num [northPoleS2])
    (fun w hw => by
      have hwS : w = southPoleS2Step2 := by
        have hsq := sphereS2_norm_sq_coords w
        apply Subtype.ext; ext i; fin_cases i
        · change w.1 0 = 0; nlinarith [sq_nonneg (w.1 0), sq_nonneg (w.1 1)]
        · change w.1 1 = 0; nlinarith [sq_nonneg (w.1 0), sq_nonneg (w.1 1)]
        · exact hw
      change (mobiusShiftFun a w.1) 2 < 1
      have h0 : sphereS2HemisphereMinus 0 = southPoleS2Step2.1 := by
        ext i; fin_cases i <;> simp [sphereS2HemisphereMinus, stereoDenom, southPoleS2Step2]
      rw [hwS, ← h0, mobiusShiftFun_hemisphereMinus, zero_add]
      change (a 0 ^ 2 + a 1 ^ 2 - 1) / (1 + a 0 ^ 2 + a 1 ^ 2) < 1
      have hd : 0 < 1 + a 0 ^ 2 + a 1 ^ 2 := by positivity
      rw [div_lt_one hd]; linarith)
    (fun u hu => by
      -- Explicit formula in `sphereUPlus`: `f(z) = ((z₀ + a₀(z₀²+z₁²))/D, (z₁ + a₁(z₀²+z₁²))/D)`
      -- where `D = (1 + a₀ z₀ + a₁ z₁)² + (a₀ z₁ - a₁ z₀)²`, whose Jacobian is `[[A, B], [-B, A]]`
      -- with `det = A² + B² = 1 / D² > 0` everywhere!
      let D_fn : Euc 2 → ℝ := fun z =>
        (1 + a 0 * z 0 + a 1 * z 1) ^ 2 + (a 0 * z 1 - a 1 * z 0) ^ 2
      have hden_eq : ∀ z : Euc 2,
          1 + (mobiusShiftFun a (sphereS2HemispherePlus z)) 2 =
            4 * D_fn z / ((1 + z 0 ^ 2 + z 1 ^ 2) *
              (2 + 2 * (a 0 * (sphereS2HemispherePlus z 0) + a 1 * (sphereS2HemispherePlus z 1)) +
               (a 0 ^ 2 + a 1 ^ 2) * (1 - sphereS2HemispherePlus z 2))) := fun z => by
        have hd : 0 < 1 + z 0 ^ 2 + z 1 ^ 2 := by positivity
        have hn1 : ‖sphereS2HemispherePlus z‖ = 1 :=
          mem_sphere_zero_iff_norm.mp (sphereS2HemispherePlus_mem_sphere z)
        have hM_pos := mobiusShiftDenom_pos a ⟨sphereS2HemispherePlus z, sphereS2HemispherePlus_mem_sphere z⟩
        rw [mobiusShiftFun_of_norm_eq_one hn1]
        simp only [WithLp.ofLp_toLp, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
        set M := 2 + 2 * (a 0 * sphereS2HemispherePlus z 0 + a 1 * sphereS2HemispherePlus z 1) +
          (a 0 ^ 2 + a 1 ^ 2) * (1 - sphereS2HemispherePlus z 2)
        have hM_val : M = 2 * (D_fn z + z 0 ^ 2 + z 1 ^ 2) / (1 + z 0 ^ 2 + z 1 ^ 2) := by
          dsimp only [M, D_fn]
          simp only [sphereS2HemispherePlus, stereoDenom, WithLp.ofLp_toLp, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
          field_simp [hd.ne']; ring
        have h1m : 1 - sphereS2HemispherePlus z 2 = 2 * (z 0 ^ 2 + z 1 ^ 2) / (1 + z 0 ^ 2 + z 1 ^ 2) := by
          simp only [sphereS2HemispherePlus, stereoDenom, WithLp.ofLp_toLp, Matrix.cons_val_two,
            Matrix.head_cons, Matrix.tail_cons]
          field_simp [hd.ne']; ring
        have hM_ne : M ≠ 0 := hM_pos.ne'
        have h1 : 1 + (M - 2 * (1 - sphereS2HemispherePlus z 2)) / M =
            2 * (M - (1 - sphereS2HemispherePlus z 2)) / M := by field_simp [hM_ne]; ring
        rw [h1, hM_val, h1m]
        have hsub : 2 * (D_fn z + z 0 ^ 2 + z 1 ^ 2) / (1 + z 0 ^ 2 + z 1 ^ 2) -
            2 * (z 0 ^ 2 + z 1 ^ 2) / (1 + z 0 ^ 2 + z 1 ^ 2) =
            2 * D_fn z / (1 + z 0 ^ 2 + z 1 ^ 2) := by field_simp [hd.ne']; ring
        rw [hsub]
        have hM_val' : 2 * (D_fn z + z 0 ^ 2 + z 1 ^ 2) / (1 + z 0 ^ 2 + z 1 ^ 2) = M := hM_val.symm
        rw [hM_val']
        field_simp [hd.ne', hM_ne]; ring
      have hDu_ne : D_fn u ≠ 0 := by
        intro h0
        have h1 := hden_eq u; rw [h0] at h1; norm_num at h1; linarith
      have hDu_pos : 0 < D_fn u := lt_of_le_of_ne (by dsimp only [D_fn]; positivity) hDu_ne.symm
      have hmemP : ∀ z : Euc 2, mobiusShiftFun a (sphereS2HemispherePlus z) ∈ SphereS2 := fun z =>
        mobiusShiftFun_on_sphere a ⟨sphereS2HemispherePlus z, sphereS2HemispherePlus_mem_sphere z⟩
      have hev : (fun z : Euc 2 => sphereUPlus ⟨mobiusShiftFun a (sphereS2HemispherePlus z), hmemP z⟩) =ᶠ[𝓝 u]
          (fun z : Euc 2 => WithLp.toLp 2 ![(z 0 + a 0 * (z 0 ^ 2 + z 1 ^ 2)) / D_fn z,
                                            (z 1 + a 1 * (z 0 ^ 2 + z 1 ^ 2)) / D_fn z]) := by
        have hopen : IsOpen {z : Euc 2 | D_fn z ≠ 0} := isOpen_ne.preimage (by dsimp only [D_fn]; fun_prop)
        filter_upwards [hopen.mem_nhds hDu_ne] with z hz
        have hd : 0 < 1 + z 0 ^ 2 + z 1 ^ 2 := by positivity
        have hn1 : ‖sphereS2HemispherePlus z‖ = 1 :=
          mem_sphere_zero_iff_norm.mp (sphereS2HemispherePlus_mem_sphere z)
        have hM_pos := mobiusShiftDenom_pos a ⟨sphereS2HemispherePlus z, sphereS2HemispherePlus_mem_sphere z⟩
        set M_den : ℝ := 2 + 2 * (a 0 * sphereS2HemispherePlus z 0 + a 1 * sphereS2HemispherePlus z 1) +
            (a 0 ^ 2 + a 1 ^ 2) * (1 - sphereS2HemispherePlus z 2)
        have hM_ne : M_den ≠ 0 := hM_pos.ne'
        ext i; match i with
        | 0 =>
          change (mobiusShiftFun a (sphereS2HemispherePlus z)) 0 /
              (1 + (mobiusShiftFun a (sphereS2HemispherePlus z)) 2) =
            (z 0 + a 0 * (z 0 ^ 2 + z 1 ^ 2)) / D_fn z
          rw [hden_eq z, mobiusShiftFun_of_norm_eq_one hn1]
          simp only [Matrix.cons_val_zero]
          have hnum : sphereS2HemispherePlus z 0 + a 0 * (1 - sphereS2HemispherePlus z 2) =
              2 * (z 0 + a 0 * (z 0 ^ 2 + z 1 ^ 2)) / (1 + z 0 ^ 2 + z 1 ^ 2) := by
            simp only [sphereS2HemispherePlus, stereoDenom, WithLp.ofLp_toLp, Matrix.cons_val_zero,
              Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
            field_simp [hd.ne']; ring
          change (2 * (sphereS2HemispherePlus z 0 + a 0 * (1 - sphereS2HemispherePlus z 2)) / M_den) /
            (4 * D_fn z / ((1 + z 0 ^ 2 + z 1 ^ 2) * M_den)) = _
          rw [hnum]; field_simp [hd.ne', hM_ne, hz]; ring
        | 1 =>
          change (mobiusShiftFun a (sphereS2HemispherePlus z)) 1 /
              (1 + (mobiusShiftFun a (sphereS2HemispherePlus z)) 2) =
            (z 1 + a 1 * (z 0 ^ 2 + z 1 ^ 2)) / D_fn z
          rw [hden_eq z, mobiusShiftFun_of_norm_eq_one hn1]
          simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
          have hnum : sphereS2HemispherePlus z 1 + a 1 * (1 - sphereS2HemispherePlus z 2) =
              2 * (z 1 + a 1 * (z 0 ^ 2 + z 1 ^ 2)) / (1 + z 0 ^ 2 + z 1 ^ 2) := by
            simp only [sphereS2HemispherePlus, stereoDenom, WithLp.ofLp_toLp, Matrix.cons_val_one,
              Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
            field_simp [hd.ne']; ring
          change (2 * (sphereS2HemispherePlus z 1 + a 1 * (1 - sphereS2HemispherePlus z 2)) / M_den) /
            (4 * D_fn z / ((1 + z 0 ^ 2 + z 1 ^ 2) * M_den)) = _
          rw [hnum]; field_simp [hd.ne', hM_ne, hz]; ring
      rw [hev.fderiv_eq]
      let p : ℝ := 1 + a 0 * u 0 + a 1 * u 1
      let q : ℝ := a 0 * u 1 - a 1 * u 0
      let D := D_fn u
      have hD_pq : D = p ^ 2 + q ^ 2 := rfl
      let A : ℝ := (p ^ 2 - q ^ 2) / D ^ 2
      let B : ℝ := (2 * p * q) / D ^ 2
      let L : Euc 2 →L[ℝ] Euc 2 := LinearMap.toContinuousLinearMap
        { toFun := fun v => WithLp.toLp 2 ![A * v 0 + B * v 1, (-B) * v 0 + A * v 1]
          map_add' := fun x y => by ext i; fin_cases i <;> simp <;> ring
          map_smul' := fun k x => by ext i; fin_cases i <;> simp <;> ring }
      have hp0 : HasFDerivAt (fun z : Euc 2 => z 0) (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) u :=
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt
      have hp1 : HasFDerivAt (fun z : Euc 2 => z 1) (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) u :=
        (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt
      have hD_fd : HasFDerivAt D_fn
          ((2 * (p * a 0 - q * a 1)) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
           (2 * (p * a 1 + q * a 0)) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) u := by
        have h1 : HasFDerivAt (fun z : Euc 2 => 1 + a 0 * z 0 + a 1 * z 1)
            (a 0 • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) + a 1 • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) u :=
          (((hasFDerivAt_const (1 : ℝ) u).add (hp0.const_mul (a 0))).add (hp1.const_mul (a 1))).congr_fderiv (by
            ext v; simp)
        have h2 : HasFDerivAt (fun z : Euc 2 => a 0 * z 1 - a 1 * z 0)
            ((-a 1) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) + a 0 • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) u :=
          ((hp1.const_mul (a 0)).sub (hp0.const_mul (a 1))).congr_fderiv (by ext v; simp; ring)
        exact ((h1.pow 2).add (h2.pow 2)).congr_fderiv (by ext v; simp [p, q]; ring)
      have hn0 : HasFDerivAt (fun z : Euc 2 => z 0 + a 0 * (z 0 ^ 2 + z 1 ^ 2))
          ((1 + 2 * a 0 * u 0) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
           (2 * a 0 * u 1) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) u :=
        (hp0.add (((hp0.pow 2).add (hp1.pow 2)).const_mul (a 0))).congr_fderiv (by ext v; simp; ring)
      have hn1 : HasFDerivAt (fun z : Euc 2 => z 1 + a 1 * (z 0 ^ 2 + z 1 ^ 2))
          ((2 * a 1 * u 0) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
           (1 + 2 * a 1 * u 1) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) u :=
        (hp1.add (((hp0.pow 2).add (hp1.pow 2)).const_mul (a 1))).congr_fderiv (by ext v; simp; ring)
      have hf0 : HasFDerivAt (fun z : Euc 2 => (z 0 + a 0 * (z 0 ^ 2 + z 1 ^ 2)) / D_fn z)
          (A • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) + B • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) u := by
        refine (hasFDerivAt_div_step2 hn0 hD_fd hDu_ne).congr_fderiv ?_
        ext v
        simp only [add_apply, sub_apply, smul_apply, proj_apply_step2, smul_eq_mul, A, B]
        have halg : D * ((1 + 2 * a 0 * u 0) * v 0 + 2 * a 0 * u 1 * v 1) -
            (u 0 + a 0 * (u 0 ^ 2 + u 1 ^ 2)) *
              (2 * (p * a 0 - q * a 1) * v 0 + 2 * (p * a 1 + q * a 0) * v 1) =
            (p ^ 2 - q ^ 2) * v 0 + 2 * p * q * v 1 := by
          dsimp only [D, D_fn, p, q]; ring
        change (D ^ 2)⁻¹ * (D * ((1 + 2 * a 0 * u 0) * v 0 + 2 * a 0 * u 1 * v 1) -
            (u 0 + a 0 * (u 0 ^ 2 + u 1 ^ 2)) *
              (2 * (p * a 0 - q * a 1) * v 0 + 2 * (p * a 1 + q * a 0) * v 1)) = _
        rw [halg]; field_simp [hDu_pos.ne']
      have hf1 : HasFDerivAt (fun z : Euc 2 => (z 1 + a 1 * (z 0 ^ 2 + z 1 ^ 2)) / D_fn z)
          ((-B) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) + A • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) u := by
        refine (hasFDerivAt_div_step2 hn1 hD_fd hDu_ne).congr_fderiv ?_
        ext v
        simp only [add_apply, sub_apply, smul_apply, proj_apply_step2, smul_eq_mul, A, B]
        have halg : D * (2 * a 1 * u 0 * v 0 + (1 + 2 * a 1 * u 1) * v 1) -
            (u 1 + a 1 * (u 0 ^ 2 + u 1 ^ 2)) *
              (2 * (p * a 0 - q * a 1) * v 0 + 2 * (p * a 1 + q * a 0) * v 1) =
            -(2 * p * q) * v 0 + (p ^ 2 - q ^ 2) * v 1 := by
          dsimp only [D, D_fn, p, q]; ring
        change (D ^ 2)⁻¹ * (D * (2 * a 1 * u 0 * v 0 + (1 + 2 * a 1 * u 1) * v 1) -
            (u 1 + a 1 * (u 0 ^ 2 + u 1 ^ 2)) *
              (2 * (p * a 0 - q * a 1) * v 0 + 2 * (p * a 1 + q * a 0) * v 1)) = _
        rw [halg]; field_simp [hDu_pos.ne']
      have htot : HasFDerivAt (fun z : Euc 2 =>
          WithLp.toLp 2 ![(z 0 + a 0 * (z 0 ^ 2 + z 1 ^ 2)) / D_fn z,
                          (z 1 + a 1 * (z 0 ^ 2 + z 1 ^ 2)) / D_fn z]) L u := by
        have hpi : HasFDerivAt (fun z : Euc 2 => fun i : Fin 2 =>
            ![(z 0 + a 0 * (z 0 ^ 2 + z 1 ^ 2)) / D_fn z,
              (z 1 + a 1 * (z 0 ^ 2 + z 1 ^ 2)) / D_fn z] i)
            (ContinuousLinearMap.pi fun i => match i with
              | 0 => A • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) + B • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)
              | 1 => (-B) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) + A • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) u :=
          hasFDerivAt_pi.mpr fun i => by fin_cases i; exact hf0; exact hf1
        exact ((EuclideanSpace.equiv (Fin 2) ℝ).symm.hasFDerivAt.comp u hpi).congr_fderiv (by
          ext v i; fin_cases i <;> simp [L])
      rw [htot.fderiv]
      let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
      rw [← LinearMap.det_toMatrix b, Matrix.det_fin_two]
      have h00 : LinearMap.toMatrix b b L.toLinearMap 0 0 = A := by
        dsimp only [b]; rw [toMatrix_basisFun_apply_step2]; simp [L, EuclideanSpace.single]
      have h01 : LinearMap.toMatrix b b L.toLinearMap 0 1 = B := by
        dsimp only [b]; rw [toMatrix_basisFun_apply_step2]; simp [L, EuclideanSpace.single]
      have h10 : LinearMap.toMatrix b b L.toLinearMap 1 0 = -B := by
        dsimp only [b]; rw [toMatrix_basisFun_apply_step2]; simp [L, EuclideanSpace.single]
      have h11 : LinearMap.toMatrix b b L.toLinearMap 1 1 = A := by
        dsimp only [b]; rw [toMatrix_basisFun_apply_step2]; simp [L, EuclideanSpace.single]
      rw [h00, h01, h10, h11]
      have hpos : A * A - B * (-B) = 1 / D ^ 2 := by
        have hD_ne : p ^ 2 + q ^ 2 ≠ 0 := hDu_pos.ne'
        dsimp only [A, B]; rw [hD_pq]; field_simp [hD_ne]; ring
      rw [hpos]; positivity)
    (fun u _ => by
      let a' : Euc 2 := WithLp.toLp 2 ![a 0, -a 1]
      have hmemM : ∀ z : Euc 2, mobiusShiftFun a (sphereS2HemisphereMinusOriented z) ∈ SphereS2 := fun z =>
        mobiusShiftFun_on_sphere a ⟨sphereS2HemisphereMinusOriented z, sphereS2HemisphereMinusOriented_mem_sphere z⟩
      have hfun : (fun z : Euc 2 => sphereUMinus ⟨mobiusShiftFun a (sphereS2HemisphereMinusOriented z), hmemM z⟩) =
          fun z => z + a' := by
        funext z
        have h1 : mobiusShiftFun a (sphereS2HemisphereMinusOriented z) =
            sphereS2HemisphereMinusOriented (z + a') := by
          change mobiusShiftFun a (sphereS2HemisphereMinus (WithLp.toLp 2 ![z 0, -z 1])) =
            sphereS2HemisphereMinus (WithLp.toLp 2 ![(z + a') 0, -(z + a') 1])
          rw [mobiusShiftFun_hemisphereMinus]
          congr 1; ext i; fin_cases i <;> simp [a'] <;> ring
        simp only [h1]
        exact sphereUMinus_sphereS2HemisphereMinusOriented (z + a')
      rw [hfun]
      have hfd : fderiv ℝ (fun z : Euc 2 => z + a') u = ContinuousLinearMap.id ℝ (Euc 2) :=
        ((hasFDerivAt_id u).add_const a').fderiv
      rw [hfd]
      change 0 < LinearMap.det (LinearMap.id : Euc 2 →ₗ[ℝ] Euc 2)
      rw [LinearMap.det_id]
      exact zero_lt_one)

end OrientationPreservingS2

/-! ## Part 4 — `AnnularSmoothFramedNeckData` & Exact Algebraic Intersection Additivity -/

section AnnularSmoothFramedNeck

/-- **Annular Smooth Framed Neck Gluing Data (`AnnularSmoothFramedNeckData`)**:
Glues two `AnnularCInfFramedSphere M K`s `S₁` and `S₂` along a smooth 4D neck chart `ψ` defined on
an open neighborhood `U_ψ ⊆ Euc4` of the neck image `neckModelMap ε '' ({|w 2| < 3/8} × {‖v‖² ≤ 2})`.
Uses `annularRadialPullback` to extend cleanly to all of `annularSphereDomain = {x ≠ 0} × ℝ²` with
**ZERO** nullhomotopy assumption on `S₁`, `S₂`, or `M`! -/
structure AnnularSmoothFramedNeckData
    {K : Set M} (S₁ S₂ : AnnularCInfFramedSphere M K) where
  ε : ℝ
  hε_pos : 0 < ε
  hε_le : ε ≤ 1 / 4
  U_ψ : Set Euc4
  isOpen_U_ψ : IsOpen U_ψ
  ψ : Euc4 → M
  contMDiffOn_ψ : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ ψ U_ψ
  neck_maps_to_U_ψ : ∀ (w : SphereS2) (v : Euc 2), |w.1 2| < 3 / 8 → ‖v‖ ^ 2 ≤ 2 →
    neckModelMap ε (w.1, v) ∈ U_ψ
  neck_disj_K : ∀ p : SphereS2 × ClosedD2, |p.1.1 2| ≤ 1 / 4 →
    ψ (neckModelMap ε (p.1.1, p.2.1)) ∉ K
  neck_loc_inj : ∀ p : SphereS2 × ClosedD2, |p.1.1 2| ≤ 1 / 4 →
    ∃ U ∈ 𝓝 p, Set.InjOn (fun q : SphereS2 × ClosedD2 => ψ (neckModelMap ε (q.1.1, q.2.1))) U
  agree_north : ∀ (w : SphereS2) (v : Euc 2), 1 / 8 < w.1 2 → w.1 2 < 3 / 8 → ‖v‖ ^ 2 ≤ 2 →
    S₁.extMap (reparamSphereNorth w.1, v) = ψ (neckModelMap ε (w.1, v))
  agree_south : ∀ (w : SphereS2) (v : Euc 2), -3 / 8 < w.1 2 → w.1 2 < -1 / 8 → ‖v‖ ^ 2 ≤ 2 →
    S₂.extMap (reparamSphereSouth w.1, v) = ψ (neckModelMap ε (w.1, v))

/-- **Explicit Annular `C^∞` Framed Connected Sum (`AnnularSmoothFramedNeckData.toAnnularCInfFramedSphere`)**:
Glues `S₁` (on `{w 2 ≥ 1/4}`) and `S₂` (on `{w 2 ≤ -1/4}`) along the smooth framed neck
`ψ ∘ neckModelMap ε` into a genuine `AnnularCInfFramedSphere M K`! -/
def AnnularSmoothFramedNeckData.toAnnularCInfFramedSphere
    {K : Set M} {S₁ S₂ : AnnularCInfFramedSphere M K} (N : AnnularSmoothFramedNeckData S₁ S₂) :
    AnnularCInfFramedSphere M K :=
  let rawExt : Euc 3 × Euc 2 → M := fun q =>
    if 1 / 4 < q.1 2 then S₁.extMap (reparamSphereNorth q.1, q.2)
    else if q.1 2 < -1 / 4 then S₂.extMap (reparamSphereSouth q.1, q.2)
    else N.ψ (neckModelMap N.ε q)
  let extM : Euc 3 × Euc 2 → M := fun p => rawExt (annularRadialPullback p)
  have hraw_eq_N : ∀ (w : SphereS2) (v : Euc 2), 1 / 8 < w.1 2 → ‖v‖ ^ 2 ≤ 2 →
      rawExt (w.1, v) = S₁.extMap (reparamSphereNorth w.1, v) := by
    intro w v hw hv
    dsimp only [rawExt]
    split_ifs with h1 h2
    · rfl
    · linarith
    · exact (N.agree_north w v hw (by linarith) hv).symm
  have hraw_eq_S : ∀ (w : SphereS2) (v : Euc 2), w.1 2 < -1 / 8 → ‖v‖ ^ 2 ≤ 2 →
      rawExt (w.1, v) = S₂.extMap (reparamSphereSouth w.1, v) := by
    intro w v hw hv
    dsimp only [rawExt]
    split_ifs with h1 h2
    · linarith
    · rfl
    · exact (N.agree_south w v (by linarith) hw hv).symm
  have hraw_eq_M : ∀ (w : SphereS2) (v : Euc 2), -3 / 8 < w.1 2 → w.1 2 < 3 / 8 → ‖v‖ ^ 2 ≤ 2 →
      rawExt (w.1, v) = N.ψ (neckModelMap N.ε (w.1, v)) := by
    intro w v hw1 hw2 hv
    dsimp only [rawExt]
    split_ifs with h1 h2
    · exact N.agree_north w v (by linarith) hw2 hv
    · exact N.agree_south w v hw1 (by linarith) hv
    · rfl
  have hExt_md : ContMDiffOn (𝓘(ℝ, Euc 3 × Euc 2)) (𝓘(ℝ, Euc4)) ∞ extM annularSphereDomain := by
    intro p hp
    have hpull_cd : ContDiffAt ℝ ∞ annularRadialPullback p :=
      contDiffOn_annularRadialPullback.contDiffAt (isOpen_annularSphereDomain.mem_nhds hp)
    have hpull_mem := annularRadialPullback_mem_target hp
    let w₀ : SphereS2 := ⟨(annularRadialPullback p).1, hpull_mem.1⟩
    let v₀ : Euc 2 := (annularRadialPullback p).2
    have hcont_z : ContinuousAt (fun q : Euc 3 × Euc 2 => (annularRadialPullback q).1 2) p :=
      ((PiLp.continuous_apply 2 _ 2).comp continuous_fst).continuousAt.comp hpull_cd.continuousAt
    by_cases hN : 1 / 8 < w₀.1 2
    · have hev : extM =ᶠ[𝓝 p] fun q =>
          S₁.extMap (reparamSphereNorth (annularRadialPullback q).1, (annularRadialPullback q).2) := by
        have h1 : ∀ᶠ q in 𝓝 p, q ∈ annularSphereDomain := isOpen_annularSphereDomain.mem_nhds hp
        have h2 : ∀ᶠ q in 𝓝 p, 1 / 8 < (annularRadialPullback q).1 2 :=
          hcont_z.eventually (isOpen_Ioi.mem_nhds hN)
        filter_upwards [h1, h2] with q hq1 hq2
        have hm := annularRadialPullback_mem_target hq1
        exact hraw_eq_N ⟨(annularRadialPullback q).1, hm.1⟩ (annularRadialPullback q).2 hq2 hm.2
      have hrep_mem : (reparamSphereNorth w₀.1, v₀) ∈ annularSphereDomain :=
        mem_annularSphereDomain_of_sphere ⟨reparamSphereNorth w₀.1, reparamSphereNorth_mem_sphere hN⟩ v₀
      have hcd_inner : ContDiffAt ℝ ∞ (fun q : Euc 3 × Euc 2 =>
          (reparamSphereNorth (annularRadialPullback q).1, (annularRadialPullback q).2)) p := by
        have h1 : ContDiffAt ℝ ∞ (fun q : Euc 3 × Euc 2 => reparamSphereNorth (annularRadialPullback q).1) p :=
          ContDiffAt.comp (g := reparamSphereNorth) p (contDiffAt_reparamSphereNorth hN)
            (contDiffAt_fst.comp p hpull_cd)
        exact h1.prodMk (contDiffAt_snd.comp p hpull_cd)
      have hmd : ContMDiffAt (𝓘(ℝ, Euc 3 × Euc 2)) (𝓘(ℝ, Euc4)) ∞
          (fun q => S₁.extMap (reparamSphereNorth (annularRadialPullback q).1, (annularRadialPullback q).2)) p :=
        (S₁.contMDiffOn_extMap.contMDiffAt (isOpen_annularSphereDomain.mem_nhds hrep_mem)).comp p
          hcd_inner.contMDiffAt
      exact (hmd.congr_of_eventuallyEq hev).contMDiffWithinAt
    · by_cases hS : w₀.1 2 < -1 / 8
      · have hev : extM =ᶠ[𝓝 p] fun q =>
            S₂.extMap (reparamSphereSouth (annularRadialPullback q).1, (annularRadialPullback q).2) := by
          have h1 : ∀ᶠ q in 𝓝 p, q ∈ annularSphereDomain := isOpen_annularSphereDomain.mem_nhds hp
          have h2 : ∀ᶠ q in 𝓝 p, (annularRadialPullback q).1 2 < -1 / 8 :=
            hcont_z.eventually (isOpen_Iio.mem_nhds hS)
          filter_upwards [h1, h2] with q hq1 hq2
          have hm := annularRadialPullback_mem_target hq1
          exact hraw_eq_S ⟨(annularRadialPullback q).1, hm.1⟩ (annularRadialPullback q).2 hq2 hm.2
        have hrep_mem : (reparamSphereSouth w₀.1, v₀) ∈ annularSphereDomain :=
          mem_annularSphereDomain_of_sphere ⟨reparamSphereSouth w₀.1, reparamSphereSouth_mem_sphere hS⟩ v₀
        have hcd_inner : ContDiffAt ℝ ∞ (fun q : Euc 3 × Euc 2 =>
            (reparamSphereSouth (annularRadialPullback q).1, (annularRadialPullback q).2)) p := by
          have h1 : ContDiffAt ℝ ∞ (fun q : Euc 3 × Euc 2 => reparamSphereSouth (annularRadialPullback q).1) p :=
            ContDiffAt.comp (g := reparamSphereSouth) p (contDiffAt_reparamSphereSouth hS)
              (contDiffAt_fst.comp p hpull_cd)
          exact h1.prodMk (contDiffAt_snd.comp p hpull_cd)
        have hmd : ContMDiffAt (𝓘(ℝ, Euc 3 × Euc 2)) (𝓘(ℝ, Euc4)) ∞
            (fun q => S₂.extMap (reparamSphereSouth (annularRadialPullback q).1, (annularRadialPullback q).2)) p :=
          (S₂.contMDiffOn_extMap.contMDiffAt (isOpen_annularSphereDomain.mem_nhds hrep_mem)).comp p
            hcd_inner.contMDiffAt
        exact (hmd.congr_of_eventuallyEq hev).contMDiffWithinAt
      · push Not at hN hS
        have habs : |w₀.1 2| < 3 / 8 := abs_lt.mpr ⟨by linarith, by linarith⟩
        have hev : extM =ᶠ[𝓝 p] fun q => N.ψ (neckModelMap N.ε (annularRadialPullback q)) := by
          have h1 : ∀ᶠ q in 𝓝 p, q ∈ annularSphereDomain := isOpen_annularSphereDomain.mem_nhds hp
          have h2 : ∀ᶠ q in 𝓝 p, -3 / 8 < (annularRadialPullback q).1 2 ∧ (annularRadialPullback q).1 2 < 3 / 8 :=
            hcont_z.eventually (isOpen_Ioo.mem_nhds ⟨by linarith, by linarith⟩)
          filter_upwards [h1, h2] with q hq1 ⟨hq2, hq3⟩
          have hm := annularRadialPullback_mem_target hq1
          exact hraw_eq_M ⟨(annularRadialPullback q).1, hm.1⟩ (annularRadialPullback q).2 hq2 hq3 hm.2
        have hU_mem : neckModelMap N.ε (annularRadialPullback p) ∈ N.U_ψ :=
          N.neck_maps_to_U_ψ w₀ v₀ habs hpull_mem.2
        have hcd_nm : ContDiffAt ℝ ∞ (fun q => neckModelMap N.ε (annularRadialPullback q)) p :=
          (contDiffAt_neckModelMap N.ε habs).comp p hpull_cd
        have hmd : ContMDiffAt (𝓘(ℝ, Euc 3 × Euc 2)) (𝓘(ℝ, Euc4)) ∞
            (fun q => N.ψ (neckModelMap N.ε (annularRadialPullback q))) p :=
          (N.contMDiffOn_ψ.contMDiffAt (N.isOpen_U_ψ.mem_nhds hU_mem)).comp p hcd_nm.contMDiffAt
        exact (hmd.congr_of_eventuallyEq hev).contMDiffWithinAt
  have hext_on_s2d2 : ∀ (w : SphereS2) (v : ClosedD2), extM (w.1, v.1) = rawExt (w.1, v.1) :=
    fun w v => congrArg rawExt (annularRadialPullback_eq_self w v)
  have hv_sq_le : ∀ v : ClosedD2, ‖v.1‖ ^ 2 ≤ 2 := fun v => by
    have hv : ‖v.1‖ ≤ 1 := mem_closedBall_zero_iff.mp v.2
    nlinarith [norm_nonneg v.1]
  { framing := ⟨fun p => extM (p.1.1, p.2.1),
      hExt_md.continuousOn.comp_continuous
        ((continuous_subtype_val.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd))
        (fun p => mem_annularSphereDomain_of_sphere p.1 p.2.1)⟩
    disjoint_K := by
      rw [Set.disjoint_left]
      rintro _ ⟨⟨w, v⟩, rfl⟩ hmemK
      change extM (w.1, v.1) ∈ K at hmemK
      rw [hext_on_s2d2 w v] at hmemK
      dsimp only [rawExt] at hmemK
      split_ifs at hmemK with h1 h2
      · let w' : SphereS2 := ⟨reparamSphereNorth w.1, reparamSphereNorth_mem_sphere (by linarith)⟩
        rw [S₁.extMap_eq w' v] at hmemK
        exact Set.disjoint_left.mp S₁.disjoint_K ⟨(w', v), rfl⟩ hmemK
      · let w' : SphereS2 := ⟨reparamSphereSouth w.1, reparamSphereSouth_mem_sphere (by linarith)⟩
        rw [S₂.extMap_eq w' v] at hmemK
        exact Set.disjoint_left.mp S₂.disjoint_K ⟨(w', v), rfl⟩ hmemK
      · exact N.neck_disj_K (w, v) (abs_le.mpr ⟨by linarith, by linarith⟩) hmemK
    locally_injective := fun p => by
      by_cases hN : 1 / 4 < p.1.1 2
      · let w' : SphereS2 := ⟨reparamSphereNorth p.1.1, reparamSphereNorth_mem_sphere (by linarith)⟩
        obtain ⟨U₁, hU₁, hU₁_inj⟩ := S₁.locally_injective (w', p.2)
        have hopenN : IsOpen {q : SphereS2 × ClosedD2 | 1 / 4 < q.1.1 2} :=
          isOpen_Ioi.preimage ((PiLp.continuous_apply 2 _ 2).comp (continuous_subtype_val.comp continuous_fst))
        let gN : SphereS2 × ClosedD2 → SphereS2 × ClosedD2 := fun q =>
          (if h : 1 / 8 < q.1.1 2 then ⟨reparamSphereNorth q.1.1, reparamSphereNorth_mem_sphere h⟩ else w', q.2)
        have hgN_p : gN p = (w', p.2) := by
          have h18 : 1 / 8 < p.1.1 2 := by linarith
          dsimp only [gN]; rw [dite_eq_left h18]
        have hgN_cont : ContinuousAt gN p := by
          have hfst_val : ContinuousAt (fun q : SphereS2 × ClosedD2 => (gN q).1.1) p := by
            have hev : (fun q : SphereS2 × ClosedD2 => (gN q).1.1) =ᶠ[𝓝 p]
                fun q => reparamSphereNorth q.1.1 := by
              filter_upwards [hopenN.mem_nhds hN] with q hq
              have hq' : 1 / 4 < q.1.1 2 := hq
              dsimp only [gN]; rw [dite_eq_left (by linarith)]
            exact (ContinuousAt.comp (g := reparamSphereNorth)
              (f := fun q : SphereS2 × ClosedD2 => q.1.1)
              (contDiffAt_reparamSphereNorth (by linarith)).continuousAt
              (continuous_subtype_val.comp continuous_fst).continuousAt).congr hev.symm
          exact (Topology.IsInducing.subtypeVal'.continuousAt_iff.mpr hfst_val).prodMk continuous_snd.continuousAt
        refine ⟨gN ⁻¹' U₁ ∩ {q | 1 / 4 < q.1.1 2},
          Filter.inter_mem (hgN_cont.preimage_mem_nhds (hgN_p ▸ hU₁)) (hopenN.mem_nhds hN),
          fun a ha b hb hEq => ?_⟩
        have ha2 : 1 / 4 < a.1.1 2 := ha.2
        have hb2 : 1 / 4 < b.1.1 2 := hb.2
        have ha18 : 1 / 8 < a.1.1 2 := by linarith
        have hb18 : 1 / 8 < b.1.1 2 := by linarith
        have hEq' : S₁.framing (gN a) = S₁.framing (gN b) := by
          have ha' : extM (a.1.1, a.2.1) = S₁.framing (gN a) := by
            rw [hext_on_s2d2 a.1 a.2, hraw_eq_N a.1 a.2.1 ha18 (hv_sq_le a.2)]
            dsimp only [gN]; rw [dite_eq_left ha18]
            exact S₁.extMap_eq ⟨reparamSphereNorth a.1.1, reparamSphereNorth_mem_sphere ha18⟩ a.2
          have hb' : extM (b.1.1, b.2.1) = S₁.framing (gN b) := by
            rw [hext_on_s2d2 b.1 b.2, hraw_eq_N b.1 b.2.1 hb18 (hv_sq_le b.2)]
            dsimp only [gN]; rw [dite_eq_left hb18]
            exact S₁.extMap_eq ⟨reparamSphereNorth b.1.1, reparamSphereNorth_mem_sphere hb18⟩ b.2
          exact ha'.symm.trans (hEq.trans hb')
        have h1 := hU₁_inj ha.1 hb.1 hEq'
        have hv : a.2 = b.2 := by simpa [gN] using congrArg Prod.snd h1
        have hw : reparamSphereNorth a.1.1 = reparamSphereNorth b.1.1 := by
          have h := congrArg (fun q : SphereS2 × ClosedD2 => q.1.1) h1
          dsimp only [gN] at h; rw [dite_eq_left ha18, dite_eq_left hb18] at h; exact h
        have hz_eq : a.1.1 2 = b.1.1 2 :=
          strictMono_neckLatNorth.injective (congrArg (fun x : Euc 3 => x 2) hw)
        have hsc_pos : 0 < neckScaleNorth (a.1.1 2) := by
          by_cases h34 : 3 / 4 ≤ a.1.1 2
          · rw [neckScaleNorth_of_ge h34]; exact one_pos
          · push Not at h34
            have hlat_lo : -1 / 2 < neckLatNorth (a.1.1 2) := by
              have h := strictMono_neckLatNorth ha18
              rw [neckLatNorth_of_le (by norm_num)] at h; linarith
            have hlat_hi : neckLatNorth (a.1.1 2) < 3 / 4 := by
              have h := strictMono_neckLatNorth h34
              rw [neckLatNorth_of_ge le_rfl] at h; exact h
            simp only [neckScaleNorth, not_le.mpr h34, ↓reduceIte]
            exact Real.sqrt_pos.mpr (div_pos (by nlinarith) (by nlinarith))
        have hw0 : a.1.1 0 = b.1.1 0 := by
          have h := congrArg (fun x : Euc 3 => x 0) hw
          simp only [reparamSphereNorth, WithLp.ofLp_toLp, Matrix.cons_val_zero] at h
          rw [hz_eq] at h; exact mul_left_cancel₀ (hz_eq ▸ hsc_pos).ne' h
        have hw1 : a.1.1 1 = b.1.1 1 := by
          have h := congrArg (fun x : Euc 3 => x 1) hw
          simp only [reparamSphereNorth, WithLp.ofLp_toLp, Matrix.cons_val_one, Matrix.cons_val_zero] at h
          rw [hz_eq] at h; exact mul_left_cancel₀ (hz_eq ▸ hsc_pos).ne' h
        exact Prod.ext (Subtype.ext (by ext i; match i with | 0 => exact hw0 | 1 => exact hw1 | 2 => exact hz_eq)) hv
      · by_cases hS : p.1.1 2 < -1 / 4
        · let w' : SphereS2 := ⟨reparamSphereSouth p.1.1, reparamSphereSouth_mem_sphere (by linarith)⟩
          obtain ⟨U₂, hU₂, hU₂_inj⟩ := S₂.locally_injective (w', p.2)
          have hopenS : IsOpen {q : SphereS2 × ClosedD2 | q.1.1 2 < -1 / 4} :=
            isOpen_Iio.preimage ((PiLp.continuous_apply 2 _ 2).comp (continuous_subtype_val.comp continuous_fst))
          let gS : SphereS2 × ClosedD2 → SphereS2 × ClosedD2 := fun q =>
            (if h : q.1.1 2 < -1 / 8 then ⟨reparamSphereSouth q.1.1, reparamSphereSouth_mem_sphere h⟩ else w', q.2)
          have hgS_p : gS p = (w', p.2) := by
            have h18 : p.1.1 2 < -1 / 8 := by linarith
            dsimp only [gS]; rw [dite_eq_left h18]
          have hgS_cont : ContinuousAt gS p := by
            have hfst_val : ContinuousAt (fun q : SphereS2 × ClosedD2 => (gS q).1.1) p := by
              have hev : (fun q : SphereS2 × ClosedD2 => (gS q).1.1) =ᶠ[𝓝 p]
                  fun q => reparamSphereSouth q.1.1 := by
                filter_upwards [hopenS.mem_nhds hS] with q hq
                have hq' : q.1.1 2 < -1 / 4 := hq
                dsimp only [gS]; rw [dite_eq_left (by linarith)]
              exact (ContinuousAt.comp (g := reparamSphereSouth)
                (f := fun q : SphereS2 × ClosedD2 => q.1.1)
                (contDiffAt_reparamSphereSouth (by linarith)).continuousAt
                (continuous_subtype_val.comp continuous_fst).continuousAt).congr hev.symm
            exact (Topology.IsInducing.subtypeVal'.continuousAt_iff.mpr hfst_val).prodMk continuous_snd.continuousAt
          refine ⟨gS ⁻¹' U₂ ∩ {q | q.1.1 2 < -1 / 4},
            Filter.inter_mem (hgS_cont.preimage_mem_nhds (hgS_p ▸ hU₂)) (hopenS.mem_nhds hS),
            fun a ha b hb hEq => ?_⟩
          have ha2 : a.1.1 2 < -1 / 4 := ha.2
          have hb2 : b.1.1 2 < -1 / 4 := hb.2
          have ha18 : a.1.1 2 < -1 / 8 := by linarith
          have hb18 : b.1.1 2 < -1 / 8 := by linarith
          have hEq' : S₂.framing (gS a) = S₂.framing (gS b) := by
            have ha' : extM (a.1.1, a.2.1) = S₂.framing (gS a) := by
              rw [hext_on_s2d2 a.1 a.2, hraw_eq_S a.1 a.2.1 ha18 (hv_sq_le a.2)]
              dsimp only [gS]; rw [dite_eq_left ha18]
              exact S₂.extMap_eq ⟨reparamSphereSouth a.1.1, reparamSphereSouth_mem_sphere ha18⟩ a.2
            have hb' : extM (b.1.1, b.2.1) = S₂.framing (gS b) := by
              rw [hext_on_s2d2 b.1 b.2, hraw_eq_S b.1 b.2.1 hb18 (hv_sq_le b.2)]
              dsimp only [gS]; rw [dite_eq_left hb18]
              exact S₂.extMap_eq ⟨reparamSphereSouth b.1.1, reparamSphereSouth_mem_sphere hb18⟩ b.2
            exact ha'.symm.trans (hEq.trans hb')
          have h1 := hU₂_inj ha.1 hb.1 hEq'
          have hv : a.2 = b.2 := by simpa [gS] using congrArg Prod.snd h1
          have hw : reparamSphereSouth a.1.1 = reparamSphereSouth b.1.1 := by
            have h := congrArg (fun q : SphereS2 × ClosedD2 => q.1.1) h1
            dsimp only [gS] at h; rw [dite_eq_left ha18, dite_eq_left hb18] at h; exact h
          have hz_eq : a.1.1 2 = b.1.1 2 :=
            strictMono_neckLatSouth.injective (congrArg (fun x : Euc 3 => x 2) hw)
          have hsc_pos : 0 < neckScaleNorth (-a.1.1 2) := by
            by_cases h34 : 3 / 4 ≤ -a.1.1 2
            · rw [neckScaleNorth_of_ge h34]; exact one_pos
            · push Not at h34
              have hlat_lo : -1 / 2 < neckLatNorth (-a.1.1 2) := by
                have h := strictMono_neckLatNorth (by linarith : (1 / 8 : ℝ) < -a.1.1 2)
                rw [neckLatNorth_of_le (by norm_num)] at h; linarith
              have hlat_hi : neckLatNorth (-a.1.1 2) < 3 / 4 := by
                have h := strictMono_neckLatNorth h34
                rw [neckLatNorth_of_ge le_rfl] at h; exact h
              simp only [neckScaleNorth, not_le.mpr h34, ↓reduceIte]
              exact Real.sqrt_pos.mpr (div_pos (by nlinarith) (by nlinarith))
          have hw0 : a.1.1 0 = b.1.1 0 := by
            have h := congrArg (fun x : Euc 3 => x 0) hw
            simp only [reparamSphereSouth, WithLp.ofLp_toLp, Matrix.cons_val_zero] at h
            rw [hz_eq] at h; exact mul_left_cancel₀ (hz_eq ▸ hsc_pos).ne' h
          have hw1 : a.1.1 1 = b.1.1 1 := by
            have h := congrArg (fun x : Euc 3 => x 1) hw
            simp only [reparamSphereSouth, WithLp.ofLp_toLp, Matrix.cons_val_one, Matrix.cons_val_zero] at h
            rw [hz_eq] at h; exact mul_left_cancel₀ (hz_eq ▸ hsc_pos).ne' h
          exact Prod.ext (Subtype.ext (by ext i; match i with | 0 => exact hw0 | 1 => exact hw1 | 2 => exact hz_eq)) hv
        · push Not at hN hS
          obtain ⟨U, hU, hU_inj⟩ := N.neck_loc_inj p (abs_le.mpr ⟨by linarith, hN⟩)
          have hopenM : IsOpen {q : SphereS2 × ClosedD2 | -3 / 8 < q.1.1 2 ∧ q.1.1 2 < 3 / 8} :=
            (isOpen_Ioi.preimage ((PiLp.continuous_apply 2 _ 2).comp (continuous_subtype_val.comp continuous_fst))).inter
              (isOpen_Iio.preimage ((PiLp.continuous_apply 2 _ 2).comp (continuous_subtype_val.comp continuous_fst)))
          refine ⟨U ∩ {q | -3 / 8 < q.1.1 2 ∧ q.1.1 2 < 3 / 8},
            Filter.inter_mem hU (hopenM.mem_nhds ⟨by linarith, by linarith⟩),
            fun a ha b hb hEq => hU_inj ha.1 hb.1 ?_⟩
          have ha' : extM (a.1.1, a.2.1) = N.ψ (neckModelMap N.ε (a.1.1, a.2.1)) := by
            rw [hext_on_s2d2 a.1 a.2]; exact hraw_eq_M a.1 a.2.1 ha.2.1 ha.2.2 (hv_sq_le a.2)
          have hb' : extM (b.1.1, b.2.1) = N.ψ (neckModelMap N.ε (b.1.1, b.2.1)) := by
            rw [hext_on_s2d2 b.1 b.2]; exact hraw_eq_M b.1 b.2.1 hb.2.1 hb.2.2 (hv_sq_le b.2)
          exact ha'.symm.trans (hEq.trans hb')
    extMap := extM
    contMDiffOn_extMap := hExt_md
    extMap_eq := fun _ _ => rfl }

lemma AnnularSmoothFramedNeckData.toAnnular_framing_eq {K : Set M}
    {S₁ S₂ : AnnularCInfFramedSphere M K} (N : AnnularSmoothFramedNeckData S₁ S₂)
    (w : SphereS2) (v : ClosedD2) :
    N.toAnnularCInfFramedSphere.framing (w, v) =
      if 1 / 4 < w.1 2 then S₁.extMap (reparamSphereNorth w.1, v.1)
      else if w.1 2 < -1 / 4 then S₂.extMap (reparamSphereSouth w.1, v.1)
      else N.ψ (neckModelMap N.ε (w.1, v.1)) := by
  change (if 1 / 4 < (annularRadialPullback (w.1, v.1)).1 2 then _ else _) = _
  rw [annularRadialPullback_eq_self w v]

/-- **Exact Core Decomposition of `AnnularSmoothFramedNeckData.toAnnularCInfFramedSphere`**: -/
theorem AnnularSmoothFramedNeckData.range_core_subset {K : Set M}
    {S₁ S₂ : AnnularCInfFramedSphere M K} (N : AnnularSmoothFramedNeckData S₁ S₂) :
    Set.range N.toAnnularCInfFramedSphere.core ⊆
      (S₁.core '' {w : SphereS2 | -1 / 4 ≤ w.1 2}) ∪
      (S₂.core '' {w : SphereS2 | w.1 2 ≤ 1 / 4}) ∪
      (N.ψ '' {x : Euc4 | ∃ w : SphereS2, |w.1 2| ≤ 1 / 4 ∧ x = neckModelMap N.ε (w.1, 0)}) := by
  rintro _ ⟨w, rfl⟩
  change N.toAnnularCInfFramedSphere.framing (w, ⟨0, mem_closedBall_self zero_le_one⟩) ∈ _
  rw [N.toAnnular_framing_eq w ⟨0, mem_closedBall_self zero_le_one⟩]
  split_ifs with h1 h2
  · left; left
    let w' : SphereS2 := ⟨reparamSphereNorth w.1, reparamSphereNorth_mem_sphere (by linarith)⟩
    refine ⟨w', ?_, (S₁.extMap_eq w' ⟨0, mem_closedBall_self zero_le_one⟩).symm⟩
    have hmono := strictMono_neckLatNorth h1
    rw [neckLatNorth_of_le (by norm_num)] at hmono
    change -1 / 4 ≤ neckLatNorth (w.1 2); linarith
  · left; right
    let w' : SphereS2 := ⟨reparamSphereSouth w.1, reparamSphereSouth_mem_sphere (by linarith)⟩
    refine ⟨w', ?_, (S₂.extMap_eq w' ⟨0, mem_closedBall_self zero_le_one⟩).symm⟩
    have hmono := strictMono_neckLatSouth h2
    rw [neckLatSouth_of_ge (z := -1 / 4) (by norm_num)] at hmono
    change neckLatSouth (w.1 2) ≤ 1 / 4; linarith
  · right
    exact ⟨neckModelMap N.ε (w.1, 0), ⟨w, abs_le.mpr ⟨by linarith, by linarith⟩, rfl⟩, rfl⟩

set_option maxHeartbeats 800000 in
/-- **Exact Sign-Preserving Bijection & Algebraic Intersection Additivity for
`AnnularSmoothFramedNeckData.toAnnularCInfFramedSphere`**: -/
theorem AnnularSmoothFramedNeckData.intersection_sum_add
    (orient : SmoothOrientation4D M) {K : Set M}
    {S₁ S₂ : AnnularCInfFramedSphere M K} (N : AnnularSmoothFramedNeckData S₁ S₂)
    {X : Type*} (α : X → M) (α_loc : X → Euc 2 → M) (x_coord : X → Euc 2)
    (hAvoidNeck : ∀ (a : X) (w : SphereS2), |w.1 2| ≤ 3 / 4 →
      α a ≠ N.toAnnularCInfFramedSphere.core w)
    (hS1_polar : ∀ (a : X) (w : SphereS2), α a = S₁.core w → 3 / 4 < w.1 2)
    (hS2_polar : ∀ (a : X) (w : SphereS2), α a = S₂.core w → w.1 2 < -3 / 4)
    (hfin1 : {p : X × SphereS2 | α p.1 = S₁.core p.2}.Finite)
    (hfin2 : {p : X × SphereS2 | α p.1 = S₂.core p.2}.Finite) :
    let G := N.toAnnularCInfFramedSphere
    ∃ (hfinG : {p : X × SphereS2 | α p.1 = G.core p.2}.Finite),
      letI : Fintype {p : X × SphereS2 | α p.1 = G.core p.2} := hfinG.fintype
      letI : Fintype {p : X × SphereS2 | α p.1 = S₁.core p.2} := hfin1.fintype
      letI : Fintype {p : X × SphereS2 | α p.1 = S₂.core p.2} := hfin2.fintype
      (∑ p : {p : X × SphereS2 | α p.1 = G.core p.2},
        manifoldTransverseSign4D orient (α_loc p.1.1) (annularLocalCoreMap4D G p.1.2)
          (x_coord p.1.1) (sphereLocalCoord4D p.1.2)) =
      (∑ p : {p : X × SphereS2 | α p.1 = S₁.core p.2},
        manifoldTransverseSign4D orient (α_loc p.1.1) (annularLocalCoreMap4D S₁ p.1.2)
          (x_coord p.1.1) (sphereLocalCoord4D p.1.2)) +
      (∑ p : {p : X × SphereS2 | α p.1 = S₂.core p.2},
        manifoldTransverseSign4D orient (α_loc p.1.1) (annularLocalCoreMap4D S₂ p.1.2)
          (x_coord p.1.1) (sphereLocalCoord4D p.1.2)) := by
  classical
  let G := N.toAnnularCInfFramedSphere
  have hG_eq_S1_nhds : ∀ {w : SphereS2}, 3 / 4 < w.1 2 →
      annularLocalCoreMap4D G w =ᶠ[𝓝 (sphereLocalCoord4D w)] annularLocalCoreMap4D S₁ w := by
    intro w hw
    have hopen : IsOpen {u : Euc 2 | 3 / 4 < (sphereLocalParam4D w u) 2} :=
      isOpen_Ioi.preimage ((PiLp.continuous_apply 2 _ 2).comp (contDiff_sphereLocalParam4D w).continuous)
    have h0 : 3 / 4 < (sphereLocalParam4D w (sphereLocalCoord4D w)) 2 := by
      rw [sphereLocalParam4D_apply_coord]; exact hw
    filter_upwards [hopen.mem_nhds h0] with u hu
    let wu : SphereS2 := ⟨sphereLocalParam4D w u, sphereLocalParam4D_mem_sphere w u⟩
    change G.extMap (wu.1, 0) = S₁.extMap (wu.1, 0)
    have hpull : annularRadialPullback (wu.1, (0 : Euc 2)) = (wu.1, 0) :=
      annularRadialPullback_eq_self wu ⟨0, mem_closedBall_self zero_le_one⟩
    change (if 1 / 4 < (annularRadialPullback (wu.1, (0 : Euc 2))).1 2 then _ else _) = _
    rw [hpull]
    have hu' : 3 / 4 < wu.1 2 := hu
    have hgt : 1 / 4 < wu.1 2 := by linarith
    simp only [hgt, ↓reduceIte]
    congr 2
    ext i; match i with
    | 0 => simp [reparamSphereNorth, neckScaleNorth_of_ge hu'.le]
    | 1 => simp [reparamSphereNorth, neckScaleNorth_of_ge hu'.le]
    | 2 => simp [reparamSphereNorth, neckLatNorth_of_ge hu'.le]
  have hG_eq_S2_nhds : ∀ {w : SphereS2}, w.1 2 < -3 / 4 →
      annularLocalCoreMap4D G w =ᶠ[𝓝 (sphereLocalCoord4D w)] annularLocalCoreMap4D S₂ w := by
    intro w hw
    have hopen : IsOpen {u : Euc 2 | (sphereLocalParam4D w u) 2 < -3 / 4} :=
      isOpen_Iio.preimage ((PiLp.continuous_apply 2 _ 2).comp (contDiff_sphereLocalParam4D w).continuous)
    have h0 : (sphereLocalParam4D w (sphereLocalCoord4D w)) 2 < -3 / 4 := by
      rw [sphereLocalParam4D_apply_coord]; exact hw
    filter_upwards [hopen.mem_nhds h0] with u hu
    let wu : SphereS2 := ⟨sphereLocalParam4D w u, sphereLocalParam4D_mem_sphere w u⟩
    change G.extMap (wu.1, 0) = S₂.extMap (wu.1, 0)
    have hpull : annularRadialPullback (wu.1, (0 : Euc 2)) = (wu.1, 0) :=
      annularRadialPullback_eq_self wu ⟨0, mem_closedBall_self zero_le_one⟩
    change (if 1 / 4 < (annularRadialPullback (wu.1, (0 : Euc 2))).1 2 then _ else _) = _
    rw [hpull]
    have hu' : wu.1 2 < -3 / 4 := hu
    have hng : ¬ (1 / 4 < wu.1 2) := by linarith
    have hlt : wu.1 2 < -1 / 4 := by linarith
    simp only [hng, hlt, ↓reduceIte]
    congr 2
    ext i; match i with
    | 0 => simp [reparamSphereSouth, neckScaleNorth_of_ge (by linarith : 3 / 4 ≤ -wu.1 2)]
    | 1 => simp [reparamSphereSouth, neckScaleNorth_of_ge (by linarith : 3 / 4 ≤ -wu.1 2)]
    | 2 => simp [reparamSphereSouth, neckLatSouth_of_le hu'.le]
  have hG_core_S1 : ∀ {w : SphereS2}, 3 / 4 < w.1 2 → G.core w = S₁.core w := fun hw => by
    have h := (hG_eq_S1_nhds hw).self_of_nhds
    rwa [annularLocalCoreMap4D_apply_coord G, annularLocalCoreMap4D_apply_coord S₁] at h
  have hG_core_S2 : ∀ {w : SphereS2}, w.1 2 < -3 / 4 → G.core w = S₂.core w := fun hw => by
    have h := (hG_eq_S2_nhds hw).self_of_nhds
    rwa [annularLocalCoreMap4D_apply_coord G, annularLocalCoreMap4D_apply_coord S₂] at h
  let eSum : ↥{p : X × SphereS2 | α p.1 = S₁.core p.2} ⊕ ↥{p : X × SphereS2 | α p.1 = S₂.core p.2} ≃
      ↥{p : X × SphereS2 | α p.1 = G.core p.2} :=
    { toFun := Sum.elim
        (fun p => ⟨p.1, p.2.trans (hG_core_S1 (hS1_polar p.1.1 p.1.2 p.2)).symm⟩)
        (fun p => ⟨p.1, p.2.trans (hG_core_S2 (hS2_polar p.1.1 p.1.2 p.2)).symm⟩)
      invFun := fun p =>
        if h1 : 3 / 4 < p.1.2.1 2 then Sum.inl ⟨p.1, p.2.trans (hG_core_S1 h1)⟩
        else Sum.inr ⟨p.1, p.2.trans (hG_core_S2 (by
          by_contra hge; push Not at h1 hge
          exact hAvoidNeck p.1.1 p.1.2 (abs_le.mpr ⟨by linarith, h1⟩) p.2))⟩
      left_inv := fun s => by
        cases s with
        | inl p => simp [hS1_polar p.1.1 p.1.2 p.2]
        | inr p =>
          have h2 := hS2_polar p.1.1 p.1.2 p.2
          have h1 : ¬ (3 / 4 < p.1.2.1 2) := by linarith
          simp [h1]
      right_inv := fun p => by
        by_cases h1 : 3 / 4 < p.1.2.1 2 <;> simp [h1] }
  have := hfin1.to_subtype
  have := hfin2.to_subtype
  have hfinG : {p : X × SphereS2 | α p.1 = G.core p.2}.Finite :=
    Set.finite_coe_iff.mp (Finite.of_equiv _ eSum)
  refine ⟨hfinG, ?_⟩
  have hcomp := @Equiv.sum_comp _ _ ℤ (@instFintypeSum _ _ hfin1.fintype hfin2.fintype) hfinG.fintype
    inferInstance eSum
    (fun p : ↥{p : X × SphereS2 | α p.1 = G.core p.2} =>
      manifoldTransverseSign4D orient (α_loc p.1.1) (annularLocalCoreMap4D G p.1.2)
        (x_coord p.1.1) (sphereLocalCoord4D p.1.2))
  change (@Finset.sum _ _ _ (@Finset.univ _ hfinG.fintype) _) =
    (@Finset.sum _ _ _ (@Finset.univ _ hfin1.fintype) _) +
    (@Finset.sum _ _ _ (@Finset.univ _ hfin2.fintype) _)
  rw [← hcomp, @Fintype.sum_sum_type _ _ _ hfin1.fintype hfin2.fintype]
  congr 1
  · apply Finset.sum_congr rfl; intro p _
    have hfd : fderiv ℝ (chartAt Euc4 (α_loc p.1.1 (x_coord p.1.1)) ∘ annularLocalCoreMap4D G p.1.2)
          (sphereLocalCoord4D p.1.2) =
        fderiv ℝ (chartAt Euc4 (α_loc p.1.1 (x_coord p.1.1)) ∘ annularLocalCoreMap4D S₁ p.1.2)
          (sphereLocalCoord4D p.1.2) :=
      ((hG_eq_S1_nhds (hS1_polar p.1.1 p.1.2 p.2)).fun_comp
        (chartAt Euc4 (α_loc p.1.1 (x_coord p.1.1)))).fderiv_eq
    change manifoldTransverseSign4D orient (α_loc p.1.1) (annularLocalCoreMap4D G p.1.2)
        (x_coord p.1.1) (sphereLocalCoord4D p.1.2) =
      manifoldTransverseSign4D orient (α_loc p.1.1) (annularLocalCoreMap4D S₁ p.1.2)
        (x_coord p.1.1) (sphereLocalCoord4D p.1.2)
    unfold manifoldTransverseSign4D transverseSign transverseDiffMap
    dsimp only; rw [hfd]
  · apply Finset.sum_congr rfl; intro p _
    have hfd : fderiv ℝ (chartAt Euc4 (α_loc p.1.1 (x_coord p.1.1)) ∘ annularLocalCoreMap4D G p.1.2)
          (sphereLocalCoord4D p.1.2) =
        fderiv ℝ (chartAt Euc4 (α_loc p.1.1 (x_coord p.1.1)) ∘ annularLocalCoreMap4D S₂ p.1.2)
          (sphereLocalCoord4D p.1.2) :=
      ((hG_eq_S2_nhds (hS2_polar p.1.1 p.1.2 p.2)).fun_comp
        (chartAt Euc4 (α_loc p.1.1 (x_coord p.1.1)))).fderiv_eq
    change manifoldTransverseSign4D orient (α_loc p.1.1) (annularLocalCoreMap4D G p.1.2)
        (x_coord p.1.1) (sphereLocalCoord4D p.1.2) =
      manifoldTransverseSign4D orient (α_loc p.1.1) (annularLocalCoreMap4D S₂ p.1.2)
        (x_coord p.1.1) (sphereLocalCoord4D p.1.2)
    unfold manifoldTransverseSign4D transverseSign transverseDiffMap
    dsimp only; rw [hfd]

/-- **Exact Annular Ambient-Neck Handle-Slide Additivity (`+1` Slide)**:
`annularSphereAlgInter orient S (T₁ #_N T₂) = annularSphereAlgInter orient S T₁ + annularSphereAlgInter orient S T₂`! -/
theorem annularSphereAlgInter_smoothFramedNeck_right (orient : SmoothOrientation4D M) {K₁ K₂ : Set M}
    (S : AnnularCInfFramedSphere M K₁) {T₁ T₂ : AnnularCInfFramedSphere M K₂}
    (N : AnnularSmoothFramedNeckData T₁ T₂)
    (hAvoidNeck : ∀ (x y : SphereS2), |y.1 2| ≤ 3 / 4 → S.core x ≠ N.toAnnularCInfFramedSphere.core y)
    (hT1_polar : ∀ (x y : SphereS2), S.core x = T₁.core y → 3 / 4 < y.1 2)
    (hT2_polar : ∀ (x y : SphereS2), S.core x = T₂.core y → y.1 2 < -3 / 4)
    (hfin1 : {p : SphereS2 × SphereS2 | S.core p.1 = T₁.core p.2}.Finite)
    (hfin2 : {p : SphereS2 × SphereS2 | S.core p.1 = T₂.core p.2}.Finite) :
    ∃ hfinG : {p : SphereS2 × SphereS2 | S.core p.1 = N.toAnnularCInfFramedSphere.core p.2}.Finite,
      annularSphereAlgInter orient S N.toAnnularCInfFramedSphere hfinG =
        annularSphereAlgInter orient S T₁ hfin1 + annularSphereAlgInter orient S T₂ hfin2 :=
  N.intersection_sum_add orient S.core (annularLocalCoreMap4D S) sphereLocalCoord4D
    hAvoidNeck hT1_polar hT2_polar hfin1 hfin2

/-- **Exact Annular Ambient-Neck Handle-Slide Subtraction (`-1` Slide)**:
`annularSphereAlgInter orient S (T₁ #_N T₂.reverseOrientStep2) = annularSphereAlgInter orient S T₁ - annularSphereAlgInter orient S T₂`! -/
theorem annularSphereAlgInter_smoothFramedNeck_neg_right (orient : SmoothOrientation4D M) {K₁ K₂ : Set M}
    (S : AnnularCInfFramedSphere M K₁) {T₁ T₂ : AnnularCInfFramedSphere M K₂}
    (N : AnnularSmoothFramedNeckData T₁ T₂.reverseOrientStep2)
    (hAvoidNeck : ∀ (x y : SphereS2), |y.1 2| ≤ 3 / 4 → S.core x ≠ N.toAnnularCInfFramedSphere.core y)
    (hT1_polar : ∀ (x y : SphereS2), S.core x = T₁.core y → 3 / 4 < y.1 2)
    (hT2_polar : ∀ (x y : SphereS2), S.core x = T₂.reverseOrientStep2.core y → y.1 2 < -3 / 4)
    (hfin1 : {p : SphereS2 × SphereS2 | S.core p.1 = T₁.core p.2}.Finite)
    (hfin2 : {p : SphereS2 × SphereS2 | S.core p.1 = T₂.core p.2}.Finite) :
    ∃ hfinG : {p : SphereS2 × SphereS2 | S.core p.1 = N.toAnnularCInfFramedSphere.core p.2}.Finite,
      annularSphereAlgInter orient S N.toAnnularCInfFramedSphere hfinG =
        annularSphereAlgInter orient S T₁ hfin1 - annularSphereAlgInter orient S T₂ hfin2 := by
  obtain ⟨hfinR, hR⟩ := annularSphereAlgInter_reverseOrient_rightStep2 orient S T₂ hfin2
  obtain ⟨hfinG, hG⟩ := annularSphereAlgInter_smoothFramedNeck_right orient S N
    hAvoidNeck hT1_polar hT2_polar hfin1 hfinR
  refine ⟨hfinG, ?_⟩
  rw [hG, hR, sub_eq_add_neg]

/-- Transversality preservation for `AnnularSmoothFramedNeckData.toAnnularCInfFramedSphere`! -/
theorem AnnularSmoothFramedNeckData.transverse_of_polar {K₁ K₂ : Set M}
    (S : AnnularCInfFramedSphere M K₁) {T₁ T₂ : AnnularCInfFramedSphere M K₂}
    (N : AnnularSmoothFramedNeckData T₁ T₂)
    (hAvoidNeck : ∀ (x y : SphereS2), |y.1 2| ≤ 3 / 4 → S.core x ≠ N.toAnnularCInfFramedSphere.core y)
    (hT1_polar : ∀ (x y : SphereS2), S.core x = T₁.core y → 3 / 4 < y.1 2)
    (hT2_polar : ∀ (x y : SphereS2), S.core x = T₂.core y → y.1 2 < -3 / 4)
    (hTr1 : ∀ x y : SphereS2, S.core x = T₁.core y →
      IsManifoldTransverseAt 4 (annularLocalCoreMap4D S x) (annularLocalCoreMap4D T₁ y)
        (sphereLocalCoord4D x) (sphereLocalCoord4D y))
    (hTr2 : ∀ x y : SphereS2, S.core x = T₂.core y →
      IsManifoldTransverseAt 4 (annularLocalCoreMap4D S x) (annularLocalCoreMap4D T₂ y)
        (sphereLocalCoord4D x) (sphereLocalCoord4D y)) :
    ∀ x y : SphereS2, S.core x = N.toAnnularCInfFramedSphere.core y →
      IsManifoldTransverseAt 4 (annularLocalCoreMap4D S x)
        (annularLocalCoreMap4D N.toAnnularCInfFramedSphere y)
        (sphereLocalCoord4D x) (sphereLocalCoord4D y) := by
  intro x y hEq
  let G := N.toAnnularCInfFramedSphere
  have hgt_or_lt : 3 / 4 < y.1 2 ∨ y.1 2 < -3 / 4 := by
    by_contra h; push Not at h
    exact hAvoidNeck x y (abs_le.mpr ⟨by linarith [h.2], h.1⟩) hEq
  rcases hgt_or_lt with h1 | h2
  · have hopen : IsOpen {u : Euc 2 | 3 / 4 < (sphereLocalParam4D y u) 2} :=
      isOpen_Ioi.preimage ((PiLp.continuous_apply 2 _ 2).comp (contDiff_sphereLocalParam4D y).continuous)
    have hev : annularLocalCoreMap4D G y =ᶠ[𝓝 (sphereLocalCoord4D y)] annularLocalCoreMap4D T₁ y := by
      filter_upwards [hopen.mem_nhds (by
        change 3 / 4 < (sphereLocalParam4D y (sphereLocalCoord4D y)) 2
        rw [sphereLocalParam4D_apply_coord]; exact h1)] with u hu
      let wu : SphereS2 := ⟨sphereLocalParam4D y u, sphereLocalParam4D_mem_sphere y u⟩
      have hpull := annularRadialPullback_eq_self wu ⟨0, mem_closedBall_self zero_le_one⟩
      change (if 1 / 4 < (annularRadialPullback (wu.1, (0 : Euc 2))).1 2 then _ else _) = T₁.extMap (wu.1, 0)
      rw [hpull]
      have hu' : 3 / 4 < wu.1 2 := hu
      simp only [show (1 / 4 : ℝ) < wu.1 2 by linarith, ↓reduceIte]
      congr 2; ext i; match i with
      | 0 => simp [reparamSphereNorth, neckScaleNorth_of_ge hu'.le]
      | 1 => simp [reparamSphereNorth, neckScaleNorth_of_ge hu'.le]
      | 2 => simp [reparamSphereNorth, neckLatNorth_of_ge hu'.le]
    have hcore_eq : G.core y = T₁.core y := by
      have h := hev.self_of_nhds
      rwa [annularLocalCoreMap4D_apply_coord G, annularLocalCoreMap4D_apply_coord T₁] at h
    have htr := hTr1 x y (hEq.trans hcore_eq)
    intro _
    have htr' := htr (by
      rw [annularLocalCoreMap4D_apply_coord, annularLocalCoreMap4D_apply_coord]
      exact hEq.trans hcore_eq)
    have hfd : fderiv ℝ (chartAt Euc4 (annularLocalCoreMap4D S x (sphereLocalCoord4D x)) ∘
          annularLocalCoreMap4D G y) (sphereLocalCoord4D y) =
        fderiv ℝ (chartAt Euc4 (annularLocalCoreMap4D S x (sphereLocalCoord4D x)) ∘
          annularLocalCoreMap4D T₁ y) (sphereLocalCoord4D y) :=
      (hev.fun_comp _).fderiv_eq
    dsimp only [G] at hfd
    dsimp only at htr' ⊢
    rw [hfd]
    exact htr'
  · have hopen : IsOpen {u : Euc 2 | (sphereLocalParam4D y u) 2 < -3 / 4} :=
      isOpen_Iio.preimage ((PiLp.continuous_apply 2 _ 2).comp (contDiff_sphereLocalParam4D y).continuous)
    have hev : annularLocalCoreMap4D G y =ᶠ[𝓝 (sphereLocalCoord4D y)] annularLocalCoreMap4D T₂ y := by
      filter_upwards [hopen.mem_nhds (by
        change (sphereLocalParam4D y (sphereLocalCoord4D y)) 2 < -3 / 4
        rw [sphereLocalParam4D_apply_coord]; exact h2)] with u hu
      let wu : SphereS2 := ⟨sphereLocalParam4D y u, sphereLocalParam4D_mem_sphere y u⟩
      have hpull := annularRadialPullback_eq_self wu ⟨0, mem_closedBall_self zero_le_one⟩
      change (if 1 / 4 < (annularRadialPullback (wu.1, (0 : Euc 2))).1 2 then _ else _) = T₂.extMap (wu.1, 0)
      rw [hpull]
      have hu' : wu.1 2 < -3 / 4 := hu
      have hng : ¬ (1 / 4 < wu.1 2) := by linarith
      simp only [hng, show wu.1 2 < -1 / 4 by linarith, ↓reduceIte]
      congr 2; ext i; match i with
      | 0 => simp [reparamSphereSouth, neckScaleNorth_of_ge (by linarith : 3 / 4 ≤ -wu.1 2)]
      | 1 => simp [reparamSphereSouth, neckScaleNorth_of_ge (by linarith : 3 / 4 ≤ -wu.1 2)]
      | 2 => simp [reparamSphereSouth, neckLatSouth_of_le hu'.le]
    have hcore_eq : G.core y = T₂.core y := by
      have h := hev.self_of_nhds
      rwa [annularLocalCoreMap4D_apply_coord G, annularLocalCoreMap4D_apply_coord T₂] at h
    have htr := hTr2 x y (hEq.trans hcore_eq)
    intro _
    have htr' := htr (by
      rw [annularLocalCoreMap4D_apply_coord, annularLocalCoreMap4D_apply_coord]
      exact hEq.trans hcore_eq)
    have hfd : fderiv ℝ (chartAt Euc4 (annularLocalCoreMap4D S x (sphereLocalCoord4D x)) ∘
          annularLocalCoreMap4D G y) (sphereLocalCoord4D y) =
        fderiv ℝ (chartAt Euc4 (annularLocalCoreMap4D S x (sphereLocalCoord4D x)) ∘
          annularLocalCoreMap4D T₂ y) (sphereLocalCoord4D y) :=
      (hev.fun_comp _).fderiv_eq
    dsimp only [G] at hfd
    dsimp only at htr' ⊢
    rw [hfd]
    exact htr'

end AnnularSmoothFramedNeck

end Poincare4DModern.Outer


