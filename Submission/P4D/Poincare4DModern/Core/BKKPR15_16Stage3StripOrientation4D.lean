import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage3StripGeometry4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Orientation transport for the actual sphere strip coordinates. The
reflected northern stereographic chart is a fixed linear reparametrization
of a reflected southern chart. This permits use of the verified constant
orientation-sign theorem for punctured spheres. -/

set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Filter Function
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

private lemma stage3_reflect_add (u : SphereS2) (x y : Euc 3) :
    sphereReflectTo u (x + y) = sphereReflectTo u x + sphereReflectTo u y := by
  unfold sphereReflectTo
  split_ifs
  · rfl
  · dsimp only
    rw [inner_add_left, mul_add, add_div, add_smul]
    abel

private def stage3SphereOpposite (u : SphereS2) : SphereS2 :=
  ⟨-u.1, mem_sphere_zero_iff_norm.mpr (by rw [norm_neg]; exact mem_sphere_zero_iff_norm.mp u.2)⟩

private def stage3SphereChartChange (u : SphereS2) : Euc 3 → Euc 3 :=
  sphereReflectTo (stage3SphereOpposite u) ∘ sphereReflectTo u

private lemma stage3SphereChartChange_add (u : SphereS2) (x y : Euc 3) :
    stage3SphereChartChange u (x + y) = stage3SphereChartChange u x + stage3SphereChartChange u y := by
  simp [stage3SphereChartChange, stage3_reflect_add]

private lemma stage3SphereChartChange_smul (u : SphereS2) (c : ℝ) (x : Euc 3) :
    stage3SphereChartChange u (c • x) = c • stage3SphereChartChange u x := by
  simp [stage3SphereChartChange, sphereReflectTo_smul]

private lemma stage3SphereChartChange_inner (u : SphereS2) (x y : Euc 3) :
    inner ℝ (stage3SphereChartChange u x) (stage3SphereChartChange u y) = inner ℝ x y := by
  simp [stage3SphereChartChange, sphereReflectTo_inner]

private lemma stage3SphereChartChange_north (u : SphereS2) :
    stage3SphereChartChange u northPoleS2.1 = -northPoleS2.1 := by
  have h := congrArg (sphereReflectTo (stage3SphereOpposite u))
    (sphereReflectTo_northPole (stage3SphereOpposite u))
  rw [sphereReflectTo_involutive] at h
  have hn := sphereReflectTo_smul (stage3SphereOpposite u) (-1 : ℝ) u.1
  simp only [neg_one_smul] at hn
  change northPoleS2.1 = sphereReflectTo (stage3SphereOpposite u) (-u.1) at h
  rw [hn] at h
  change sphereReflectTo (stage3SphereOpposite u) (sphereReflectTo u northPoleS2.1) = _
  rw [sphereReflectTo_northPole]
  exact neg_eq_iff_eq_neg.mp h.symm

private def stage3Horizontal (x : Euc 2) : Euc 3 :=
  WithLp.toLp 2 ![x 0,x 1,(0:ℝ)]

private lemma stage3SphereChartChange_horizontal (u : SphereS2) (x : Euc 2) :
    stage3SphereChartChange u (stage3Horizontal x) 2 = 0 := by
  have h := stage3SphereChartChange_inner u (stage3Horizontal x) northPoleS2.1
  rw [stage3SphereChartChange_north, inner_neg_right] at h
  have hi (y : Euc 3) : inner ℝ y northPoleS2.1 = y 2 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
    simp [northPoleS2]
  rw [hi, hi] at h
  change -(stage3SphereChartChange u (stage3Horizontal x) 2) = 0 at h
  linarith

/-- The horizontal part of the composition of the two Householder
reflections is an invertible linear isometry of the two-dimensional
stereographic coordinates. -/
private def stage3HorizontalChartChange (u : SphereS2) : Euc 2 →L[ℝ] Euc 2 :=
  let Q : Euc 2 →ₗ[ℝ] Euc 2 :=
    { toFun := fun x => WithLp.toLp 2
        ![stage3SphereChartChange u (stage3Horizontal x) 0,
          stage3SphereChartChange u (stage3Horizontal x) 1]
      map_add' := fun x y => by
        have hh : stage3Horizontal (x + y) = stage3Horizontal x + stage3Horizontal y := by
          ext i; fin_cases i <;> simp [stage3Horizontal]
        rw [hh, stage3SphereChartChange_add]
        ext i; fin_cases i <;> rfl
      map_smul' := fun c x => by
        have hh : stage3Horizontal (c • x) = c • stage3Horizontal x := by
          ext i; fin_cases i <;> simp [stage3Horizontal]
        rw [hh, stage3SphereChartChange_smul]
        ext i; fin_cases i <;> rfl }
  Q.toContinuousLinearMap

private lemma stage3HorizontalChartChange_lift (u : SphereS2) (x : Euc 2) :
    stage3Horizontal (stage3HorizontalChartChange u x) =
      stage3SphereChartChange u (stage3Horizontal x) := by
  ext i; fin_cases i
  · rfl
  · rfl
  · exact (stage3SphereChartChange_horizontal u x).symm

private lemma stage3HorizontalChartChange_norm (u : SphereS2) (x : Euc 2) :
    ‖stage3HorizontalChartChange u x‖ = ‖x‖ := by
  have hh (v : Euc 2) : ‖stage3Horizontal v‖ = ‖v‖ := by
    have hsq : ‖stage3Horizontal v‖ ^ 2 = ‖v‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Fin.sum_univ_two]
      simp [stage3Horizontal]
    nlinarith [norm_nonneg (stage3Horizontal v), norm_nonneg v]
  rw [← hh (stage3HorizontalChartChange u x), stage3HorizontalChartChange_lift]
  change ‖sphereReflectTo (stage3SphereOpposite u) (sphereReflectTo u (stage3Horizontal x))‖ = _
  rw [sphereReflectTo_norm, sphereReflectTo_norm, hh]

private lemma stage3HorizontalChartChange_bij (u : SphereS2) :
    Function.Bijective (stage3HorizontalChartChange u) := by
  have hinj : Function.Injective (stage3HorizontalChartChange u).toLinearMap := by
    intro x y heq
    have h := stage3HorizontalChartChange_norm u (x - y)
    change (stage3HorizontalChartChange u) x = (stage3HorizontalChartChange u) y at heq
    rw [map_sub, heq, sub_self, norm_zero] at h
    exact sub_eq_zero.mp (norm_eq_zero.mp h.symm)
  exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩

private lemma stage3_stereoDenom_change (u : SphereS2) (x : Euc 2) :
    stereoDenom (stage3HorizontalChartChange u x) = stereoDenom x := by
  have h (v : Euc 2) : stereoDenom v = 1 + ‖v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [stereoDenom, Real.norm_eq_abs, sq_abs, add_assoc]
  rw [h,h,stage3HorizontalChartChange_norm]

/-- The reflected northern chart is exactly the reflected southern chart
at the antipodal pole, composed with a fixed linear change on the parameter
plane. The latter can have either orientation; its sign is constant. -/
private theorem stage3_sphere_plus_eq_minus (u : SphereS2) (x : Euc 2) :
    sphereReflectTo u (sphereS2HemispherePlus x) =
      sphereReflectTo (stage3SphereOpposite u)
        (sphereS2HemisphereMinus (stage3HorizontalChartChange u x)) := by
  let c : ℝ := 2 / stereoDenom x
  let d : ℝ := (1 - x 0 ^ 2 - x 1 ^ 2) / stereoDenom x
  have hplus : sphereS2HemispherePlus x = c • stage3Horizontal x + d • northPoleS2.1 := by
    ext i; fin_cases i <;>
      simp [sphereS2HemispherePlus, stage3Horizontal, northPoleS2, c,d, div_mul_eq_mul_div, mul_comm]
  let y := stage3HorizontalChartChange u x
  have hxy : x 0 ^ 2 + x 1 ^ 2 = y 0 ^ 2 + y 1 ^ 2 := by
    have h := congrArg (fun r : ℝ => r ^ 2) (stage3HorizontalChartChange_norm u x)
    change ‖y‖ ^ 2 = ‖x‖ ^ 2 at h
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two] at h
    simpa [Real.norm_eq_abs, sq_abs] using h.symm
  have hyden : stereoDenom y = stereoDenom x := stage3_stereoDenom_change u x
  have hminus : sphereS2HemisphereMinus y = c • stage3Horizontal y - d • northPoleS2.1 := by
    ext i; fin_cases i
    · simp [sphereS2HemisphereMinus, stage3Horizontal, northPoleS2, c, hyden, div_mul_eq_mul_div, mul_comm]
    · simp [sphereS2HemisphereMinus, stage3Horizontal, northPoleS2, c, hyden, div_mul_eq_mul_div, mul_comm]
    · simp [sphereS2HemisphereMinus, stage3Horizontal, northPoleS2, d, hyden]
      have hnum : y 0 ^ 2 + y 1 ^ 2 - 1 = -(1 - x 0 ^ 2 - x 1 ^ 2) := by linarith
      rw [hnum, neg_div]
  have hq : stage3SphereChartChange u (sphereS2HemispherePlus x) =
      sphereS2HemisphereMinus y := by
    rw [hplus, stage3SphereChartChange_add, stage3SphereChartChange_smul,
      stage3SphereChartChange_smul, stage3SphereChartChange_north, hminus]
    rw [← stage3HorizontalChartChange_lift, smul_neg, sub_eq_add_neg]
  change sphereReflectTo (stage3SphereOpposite u) (sphereReflectTo u (sphereS2HemispherePlus x)) =
      sphereS2HemisphereMinus y at hq
  have h := congrArg (sphereReflectTo (stage3SphereOpposite u)) hq
  rwa [sphereReflectTo_involutive] at h

/-- A single orientation factor works for every point of the reflected
north stereographic parameter plane (not varying with the crossing). -/
theorem stage3_sphere_plus_constant_sign (u : SphereS2) :
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
      ∀ {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
        (orient : SmoothOrientation4D M) {K : Set M} (G : CInfFramedSphere M K)
        (β : Euc 2 → M) (x z : Euc 2),
        let y : SphereS2 := ⟨sphereReflectTo u (sphereS2HemispherePlus x),
          sphereReflectTo_mem_sphere u (sphereS2HemispherePlus_mem_sphere _)⟩
        G.core y = β z →
        manifoldTransverseSign4D orient
          (fun t => G.extMap (sphereReflectTo u (sphereS2HemispherePlus t),0)) β x z =
          ε * manifoldTransverseSign4D orient (sphereLocalCoreMap4D G y) β (sphereLocalCoord4D y) z := by
  obtain ⟨ε₀, hε₀, hsign⟩ := sphere_punctured_param_constant_sign
    (stage3SphereOpposite u) (0 : Euc 2) (c := 1) one_pos
  let L := stage3HorizontalChartChange u
  let e : ℤ := if 0 < LinearMap.det L.toLinearMap then 1 else -1
  have he : e = 1 ∨ e = -1 := by
    dsimp only [e]; split_ifs <;> simp
  refine ⟨e * ε₀, by rcases he with he|he <;> rcases hε₀ with h|h <;> simp [he,h], ?_⟩
  intro M _ _ _ orient K G β x z y hEq
  let α : Euc 2 → M := fun t => G.extMap
    (sphereReflectTo (stage3SphereOpposite u) (sphereS2HemisphereMinus ((1 : ℝ) • (t - 0))),0)
  have hα : (fun t => G.extMap (sphereReflectTo u (sphereS2HemispherePlus t),0)) = α ∘ L := by
    funext t
    change G.extMap (sphereReflectTo u (sphereS2HemispherePlus t),0) =
      G.extMap (sphereReflectTo (stage3SphereOpposite u) (sphereS2HemisphereMinus ((1 : ℝ) • (L t - 0))),0)
    rw [sub_zero, one_smul, stage3_sphere_plus_eq_minus]
  have hα_sm : ContMDiff (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ α :=
    G.contMDiff_extMap.comp
      (((contDiff_sphereReflectTo (stage3SphereOpposite u)).comp
        (contDiff_sphereS2HemisphereMinus.comp ((contDiff_id.sub contDiff_const).const_smul 1))).prodMk
          contDiff_const).contMDiff
  have hα_diff : DifferentiableAt ℝ (chartAt Euc4 (α (L x)) ∘ α) (L x) := by
    have hcd : ContDiffAt ℝ ∞ (chartAt Euc4 (α (L x)) ∘ α) (L x) :=
      contMDiffAt_iff_contDiffAt.mp <|
        ((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
          ((chartAt Euc4 _).open_source.mem_nhds (mem_chart_source _ _))).comp
          (L x) hα_sm.contMDiffAt
    exact hcd.differentiableAt (by simp)
  have hdet : LinearMap.det (fderiv ℝ L x).toLinearMap ≠ 0 := by
    rw [L.hasFDerivAt.fderiv]
    exact det_ne_zero_of_bijective_euc2 (stage3HorizontalChartChange_bij u)
  rw [hα, manifoldTransverseSign4D_comp_diffeo_left orient hα_diff L.differentiableAt hdet,
    L.hasFDerivAt.fderiv]
  let y' : SphereS2 := ⟨sphereReflectTo (stage3SphereOpposite u) (sphereS2HemisphereMinus ((1 : ℝ) • (L x - 0))),
    sphereReflectTo_mem_sphere _ (sphereS2HemisphereMinus_mem_sphere _)⟩
  have hy_eq : y' = y := by
    apply Subtype.ext
    change sphereReflectTo (stage3SphereOpposite u) (sphereS2HemisphereMinus ((1 : ℝ) • (L x - 0))) =
      sphereReflectTo u (sphereS2HemispherePlus x)
    rw [sub_zero, one_smul, stage3_sphere_plus_eq_minus]
  have hy' : G.core y' = β z := hy_eq ▸ hEq
  have hs := hsign orient G β (L x) z hy'
  change manifoldTransverseSign4D orient α β (L x) z =
    ε₀ * manifoldTransverseSign4D orient (sphereLocalCoreMap4D G y') β (sphereLocalCoord4D y') z at hs
  rw [hs, hy_eq]
  exact (mul_assoc e ε₀ _).symm

/-- A smooth local diffeomorphism of the entire Euclidean parameter plane
has constant determinant sign. The conclusion is used on the selected
strip coordinates, including their affine swaps. -/
theorem stage3_const_sign_of_regular_plane_map (T : Euc 2 → Euc 2)
    (hT : ContDiff ℝ ∞ T) (hbij : ∀ q, Function.Bijective (fderiv ℝ T q)) :
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
      ∀ q, (if 0 < LinearMap.det (fderiv ℝ T q).toLinearMap then (1:ℤ) else -1) = ε := by
  let d : Euc 2 → ℝ := fun x => LinearMap.det (fderiv ℝ T x).toLinearMap
  have hne (x : Euc 2) : d x ≠ 0 := det_ne_zero_of_bijective_euc2 (hbij x)
  have hc : Continuous d := by
    have hfd : Continuous (fderiv ℝ T) := hT.continuous_fderiv (by simp)
    let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
    have heq : d = fun x => Matrix.det (LinearMap.toMatrix b b (fderiv ℝ T x).toLinearMap) := by
      funext x; exact (LinearMap.det_toMatrix b _).symm
    rw [heq]
    refine Continuous.matrix_det (continuous_pi fun i => continuous_pi fun j => ?_)
    have hcoeff : (fun x : Euc 2 => LinearMap.toMatrix b b (fderiv ℝ T x).toLinearMap i j) =
        fun x => (fderiv ℝ T x (b j)) i := by
      funext x; simp [LinearMap.toMatrix_apply, b]
    rw [hcoeff]
    exact (PiLp.continuous_apply 2 _ i).comp
      ((ContinuousLinearMap.apply ℝ (Euc 2) (b j)).continuous.comp hfd)
  let A : Set (Euc 2) := {q | 0 < d q}
  have hA : IsOpen A := isOpen_lt continuous_const hc
  have hAc : IsOpen Aᶜ := by
    have he : Aᶜ = {q | d q < 0} := by
      ext q
      change (¬ 0 < d q) ↔ d q < 0
      exact ⟨fun h => lt_of_le_of_ne (le_of_not_gt h) (hne q), fun h => not_lt.mpr h.le⟩
    rw [he]
    exact isOpen_lt hc continuous_const
  rcases isClopen_iff.mp (show IsClopen A from ⟨isOpen_compl_iff.mp hAc, hA⟩) with ha | ha
  · refine ⟨-1, Or.inr rfl, fun q => ite_eq_right ?_⟩
    intro h
    exact (show q ∈ (∅ : Set (Euc 2)) from ha ▸ (show q ∈ A from h))
  · refine ⟨1, Or.inl rfl, fun q => ?_⟩
    have hh : q ∈ A := ha.symm ▸ Set.mem_univ q
    exact ite_eq_left hh

#print axioms stage3_sphere_plus_constant_sign
#print axioms stage3_const_sign_of_regular_plane_map
end Poincare4DModern.Core
