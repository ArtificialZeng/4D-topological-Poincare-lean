import Poincare4D.LongCylinderAmbient
import Poincare4D.WholeChartStraightening
import DifferentialGeometry.Topology.FixedPoint.Brouwer

/-! The complete affine face hyperplane has a genuine open chart in the unit
three-sphere by central projection. The map is defined on all of Euclidean
three-space, retaining every coordinate, not only on the marked face. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.GnomonicFaceChart
open Set Metric Topology
open DifferentialGeometry.Topology
open scoped Manifold
abbrev E3 := EuclideanSpace ℝ (Fin 3)
abbrev E4 := EuclideanSpace ℝ (Fin 4)
abbrev S3 := sphere (0 : E4) 1

def lift (c : ℝ) (x : E3) : E4 := WithLp.toLp 2 (Fin.cons c x)

theorem continuous_lift (c : ℝ) : Continuous (lift c) := by
  apply (EuclideanSpace.equiv (Fin 4) ℝ).symm.continuous.comp
  apply continuous_pi
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · exact continuous_const
  · exact (EuclideanSpace.proj (𝕜 := ℝ) j).continuous

theorem lift_ne_zero {c : ℝ} (hc : c ≠ 0) (x : E3) : lift c x ≠ 0 := by
  intro h
  exact hc (congrArg (fun z : E4 => z 0) h)

/-- Central projection of a full affine hyperplane with positive first coordinate. -/
def chart {c : ℝ} (hc : 0 < c) : C(E3, S3) where
  toFun x := ⟨‖lift c x‖⁻¹ • lift c x, by
    apply mem_sphere_zero_iff_norm.mpr
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr (lift_ne_zero hc.ne' x))]⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact (((continuous_lift c).norm.inv₀
      (fun x => norm_ne_zero_iff.mpr (lift_ne_zero hc.ne' x))).smul (continuous_lift c))

@[simp] theorem chart_value {c : ℝ} (hc : 0 < c) (x : E3) :
    (chart hc x : E4) = ‖lift c x‖⁻¹ • lift c x := rfl

theorem injective_chart {c : ℝ} (hc : 0 < c) : Function.Injective (chart hc) := by
  intro x y h
  have he := congrArg (fun z : S3 => (z : E4)) h
  have h0 := congrArg (fun z : E4 => z 0) he
  change ‖lift c x‖⁻¹ * c = ‖lift c y‖⁻¹ * c at h0
  have hn := mul_right_cancel₀ hc.ne' h0
  ext i
  have hi := congrArg (fun z : E4 => z i.succ) he
  change ‖lift c x‖⁻¹ * x i = ‖lift c y‖⁻¹ * y i at hi
  rw [hn] at hi
  exact mul_left_cancel₀ (inv_ne_zero (norm_ne_zero_iff.mpr (lift_ne_zero hc.ne' y))) hi

theorem isOpenMap_chart {c : ℝ} (hc : 0 < c) : IsOpenMap (chart hc) := by
  intro U hU
  have h := isOpen_range_of_isOpen_of_continuous_injective (𝓡 3) hU
    (fun x : U => chart hc (x : E3))
    ((chart hc).continuous.comp continuous_subtype_val)
    ((injective_chart hc).comp Subtype.val_injective)
  have hr : range (fun x : U => chart hc (x : E3)) = chart hc '' U := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨x, x.property, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, hx⟩, rfl⟩
  rwa [hr] at h

theorem isOpenEmbedding_chart {c : ℝ} (hc : 0 < c) : IsOpenEmbedding (chart hc) :=
  IsOpenEmbedding.of_continuous_injective_isOpenMap (chart hc).continuous
    (injective_chart hc) (isOpenMap_chart hc)

/-- Center the long-face parameter at u=3/2. Its inverse is defined on all E3. -/
def faceParameters {r : ℝ} (hr : 0 < r) : E3 ≃ₜ E3 :=
  (LongCylinderAmbient.ambient hr).symm.trans
    (((Homeomorph.addRight (-(3 / 2) : ℝ)).prodCongr (Homeomorph.refl ℂ)).trans
      CocoreBall.linearCoordinates)

theorem faceParameters_longCylinder {r : ℝ} (hr : 0 < r)
    (p : Icc (0 : ℝ) 3 × closedBall (0 : ℂ) r) :
    faceParameters hr (CocoreCylinderCoordinates.longCylinderBall hr p : E3) =
      CocoreBall.linearCoordinates ((p.1 : ℝ) - 3 / 2, (p.2 : ℂ)) := by
  change CocoreBall.linearCoordinates
    (((LongCylinderAmbient.ambient hr).symm
      (CocoreCylinderCoordinates.longCylinderBall hr p : E3)).1 + -(3 / 2),
      ((LongCylinderAmbient.ambient hr).symm
        (CocoreCylinderCoordinates.longCylinderBall hr p : E3)).2) = _
  rw [LongCylinderAmbient.ambient_symm_longCylinder]
  rfl

/-- The full chart whose unit closed ball parameter is the existing marked
long cylinder. This is ready for the proved whole-chart straightening theorem. -/
def markedChart {r : ℝ} (hr : 0 < r) : C(E3, S3) :=
  (chart (by norm_num : (0 : ℝ) < 1 / 3)).comp
    ⟨faceParameters hr, (faceParameters hr).continuous⟩

theorem isOpenEmbedding_markedChart {r : ℝ} (hr : 0 < r) :
    IsOpenEmbedding (markedChart hr) :=
  (isOpenEmbedding_chart (by norm_num : (0 : ℝ) < 1 / 3)).comp
    (faceParameters hr).isOpenEmbedding

theorem markedChart_longCylinder {r : ℝ} (hr : 0 < r)
    (p : Icc (0 : ℝ) 3 × closedBall (0 : ℂ) r) :
    (markedChart hr (CocoreCylinderCoordinates.longCylinderBall hr p : E3) : E4) =
      ‖lift (1 / 3) (CocoreBall.linearCoordinates ((p.1 : ℝ) - 3 / 2, (p.2 : ℂ)))‖⁻¹ •
        lift (1 / 3) (CocoreBall.linearCoordinates ((p.1 : ℝ) - 3 / 2, (p.2 : ℂ))) := by
  change (chart (c := (1 / 3 : ℝ)) (by norm_num) (faceParameters hr
    (CocoreCylinderCoordinates.longCylinderBall hr p : E3)) : E4) = _
  rw [faceParameters_longCylinder, chart_value]

/-- The proved whole-chart theorem supplies an actual ambient sphere
homeomorphism retaining every original closed-ball parameter. -/
theorem exists_straightening {r : ℝ} (hr : 0 < r) :
    ∃ H : S3 ≃ₜ S3, ∀ d : closedBall (0 : E3) 1,
      H (markedChart hr (d : E3)) = lowerHemisphere 2 d :=
  WholeChartStraightening.exists_chart_straightening (isOpenEmbedding_markedChart hr)

def straightening {r : ℝ} (hr : 0 < r) : S3 ≃ₜ S3 :=
  (exists_straightening hr).choose

theorem straightening_longCylinder {r : ℝ} (hr : 0 < r)
    (p : Icc (0 : ℝ) 3 × closedBall (0 : ℂ) r) :
    straightening hr (markedChart hr (CocoreCylinderCoordinates.longCylinderBall hr p : E3)) =
      lowerHemisphere 2 (CocoreCylinderCoordinates.longCylinderBall hr p) :=
  (exists_straightening hr).choose_spec (CocoreCylinderCoordinates.longCylinderBall hr p)

end Poincare4D.GnomonicFaceChart
