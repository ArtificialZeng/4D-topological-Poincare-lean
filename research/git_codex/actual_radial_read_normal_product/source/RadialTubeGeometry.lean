import RadialSmoothTubeTarget

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualRadialReadNormalProduct
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.Morse.ManifoldCellAttachment
open ProperCobordism NativeComparisonTransport ProperMorseHandleCharts ProperMorseHandleAttachment
open ActualMorseLevelSpheres ActualSmoothMorseNormalProducts
open ActualRegularMiddleLevelSmooth ActualRegularMiddleLevelBoundary
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
variable (U : Opens P) (g : CappedCylinder (U:Set P)→ℝ)
  {c : ℝ} (D : MorseChart 5 2 two_le_five c fiveModel g)
  (ε a : ℝ) (hε : 0<ε) (ha : 0<a)

/-- Actual scaled negative coordinate, with the entire original positive sphere. -/
def radialTubeModel (w : NormalSphereProduct 1) : MorseModel 5 :=
  beltModelPoint two_le_five (Real.sqrt (2*ε)) (a • w.1.val) w.2

include hε ha

theorem radialTubeModel_formula (w : NormalSphereProduct 1) :
    radialTubeModel ε a w = recombine two_le_five (a • w.1.val)
      (Real.sqrt (a^2*‖w.1.val‖^2+2*ε) • w.2.val) := by
  dsimp [radialTubeModel,beltModelPoint]
  rw [Real.sq_sqrt (by positivity : 0≤2*ε),norm_smul,Real.norm_eq_abs,
    abs_of_pos ha,mul_pow]
  congr 2
  congr 1
  ring

theorem radialTubeModel_bound (w : NormalSphereProduct 1) :
    morseNorm 5 (radialTubeModel ε a w)<Real.sqrt (2*ε+2*a^2) := by
  have hn := norm_nonneg w.1.val
  have hx := w.1.property
  have hs := beltModelPoint_norm_sq two_le_five (Real.sqrt (2*ε)) (a • w.1.val) w.2
  rw [Real.sq_sqrt (by positivity : 0≤2*ε),norm_smul,Real.norm_eq_abs,
    abs_of_pos ha,mul_pow] at hs
  have hsqrt := Real.sq_sqrt (by positivity : 0≤2*ε+2*a^2)
  have hp := Real.sqrt_nonneg (2*ε+2*a^2)
  change morseNorm 5 (beltModelPoint two_le_five (Real.sqrt (2*ε)) (a • w.1.val) w.2)<_
  have hx2 : ‖w.1.val‖^2<1 := by nlinarith
  have hm := mul_lt_mul_of_pos_left hx2 (sq_pos_of_pos ha)
  have hm0 : 0≤morseNorm 5 (beltModelPoint two_le_five (Real.sqrt (2*ε)) (a • w.1.val) w.2) := norm_nonneg _
  nlinarith

variable (hsource : Real.sqrt (2*ε+2*a^2)<D.R)
include hsource

theorem radialTubeModel_source (w : NormalSphereProduct 1) :
    radialTubeModel ε a w∈D.χ.source :=
  D.closedBall_subset_source _ ((radialTubeModel_bound ε a hε ha w).le.trans hsource.le)

def radialTubePoint (w : NormalSphereProduct 1) : FullLevel U g (c+ε) :=
  ⟨D.χ (radialTubeModel ε a w),by
    rw [D.normalForm_on _ ((radialTubeModel_bound ε a hε ha w).le.trans hsource.le)]
    change morseNormalForm two_le_five c
      (beltModelPoint two_le_five (Real.sqrt (2*ε)) (a • w.1.val) w.2)=c+ε
    rw [beltModelPoint_value,Real.sq_sqrt (by positivity : 0≤2*ε)]
    ring⟩

def radialTubeSet : Set (FullLevel U g (c+ε)) :=
  {z | z.val∈D.χ.target ∧
    morseNorm 5 (D.χ.symm z.val)<Real.sqrt (2*ε+2*a^2) ∧
    ‖negPart two_le_five (D.χ.symm z.val)‖<a}

theorem radialTubePoint_mem (w : NormalSphereProduct 1) :
    radialTubePoint U g D ε a hε ha hsource w∈radialTubeSet U g D ε a := by
  have hs := radialTubeModel_source U g D ε a hε ha hsource w
  refine ⟨D.χ.map_source hs,?_,?_⟩
  · simpa only [radialTubePoint,D.χ.left_inv hs] using radialTubeModel_bound ε a hε ha w
  · change ‖negPart two_le_five (D.χ.symm (D.χ (radialTubeModel ε a w)))‖<a
    rw [D.χ.left_inv hs]
    change ‖negPart two_le_five (beltModelPoint two_le_five (Real.sqrt (2*ε)) (a • w.1.val) w.2)‖<a
    rw [beltModelPoint_negative,norm_smul,Real.norm_eq_abs,abs_of_pos ha]
    exact (mul_lt_mul_of_pos_left w.1.property ha).trans_eq (mul_one a)

omit hε ha in
theorem radialTube_balance (z : radialTubeSet U g D ε a) :
    ‖posPart two_le_five (D.χ.symm z.val.val)‖^2=
      2*ε+‖negPart two_le_five (D.χ.symm z.val.val)‖^2 := by
  have hf := D.normalForm_on (D.χ.symm z.val.val) (z.property.2.1.le.trans hsource.le)
  rw [D.χ.right_inv z.property.1,morseNormalForm_split] at hf
  have hz:=z.val.property
  linarith

omit ha in
theorem radialTube_radius (z : radialTubeSet U g D ε a) :
    Real.sqrt ((Real.sqrt (2*ε))^2+‖negPart two_le_five (D.χ.symm z.val.val)‖^2)=
      ‖posPart two_le_five (D.χ.symm z.val.val)‖ := by
  rw [Real.sq_sqrt (by positivity : 0≤2*ε),←radialTube_balance U g D ε a hsource z,
    Real.sqrt_sq (norm_nonneg _)]

omit ha in
theorem radialTube_positive (z : radialTubeSet U g D ε a) :
    0<‖posPart two_le_five (D.χ.symm z.val.val)‖ := by
  have h:=radialTube_radius U g D ε a hε hsource z
  rw [←h]
  positivity

omit ha in
theorem radialTube_direction (z : radialTubeSet U g D ε a) :
    ‖(beltModelCoordinates two_le_five (Real.sqrt (2*ε)) (D.χ.symm z.val.val)).2‖=1 := by
  change ‖(Real.sqrt ((Real.sqrt (2*ε))^2+‖negPart two_le_five (D.χ.symm z.val.val)‖^2))⁻¹ •
    posPart two_le_five (D.χ.symm z.val.val)‖=1
  rw [radialTube_radius U g D ε a hε hsource z,norm_smul,Real.norm_eq_abs,
    abs_inv,abs_of_nonneg (norm_nonneg _),inv_mul_cancel₀
      (radialTube_positive U g D ε a hε hsource z).ne']

def radialTubeInverse (z : radialTubeSet U g D ε a) : NormalSphereProduct 1 :=
  (⟨a⁻¹ • negPart two_le_five (D.χ.symm z.val.val),by
      rw [norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos ha]
      exact (inv_mul_lt_one₀ ha).mpr z.property.2.2⟩,
   ⟨(beltModelCoordinates two_le_five (Real.sqrt (2*ε)) (D.χ.symm z.val.val)).2,
      radialTube_direction U g D ε a hε hsource z⟩)

def radialTubeMapToSet (w : NormalSphereProduct 1) : radialTubeSet U g D ε a :=
  ⟨radialTubePoint U g D ε a hε ha hsource w,
    radialTubePoint_mem U g D ε a hε ha hsource w⟩

theorem radialTube_left_inv (w : NormalSphereProduct 1) :
    radialTubeInverse U g D ε a hε ha hsource
      (radialTubeMapToSet U g D ε a hε ha hsource w)=w := by
  have hs:=radialTubeModel_source U g D ε a hε ha hsource w
  have hc:=beltModelCoordinates_point two_le_five
    (Real.sqrt_pos.mpr (by positivity : 0<2*ε)) (a • w.1.val) w.2
  apply Prod.ext
  · apply Subtype.ext
    change a⁻¹ • negPart two_le_five (D.χ.symm (D.χ (radialTubeModel ε a w)))=w.1.val
    rw [D.χ.left_inv hs]
    simp only [radialTubeModel,beltModelPoint_negative,smul_smul,inv_mul_cancel₀ ha.ne',one_smul]
  · apply Subtype.ext
    change (beltModelCoordinates two_le_five (Real.sqrt (2*ε))
      (D.χ.symm (D.χ (radialTubeModel ε a w)))).2=w.2.val
    rw [D.χ.left_inv hs]
    exact congrArg Prod.snd hc

theorem radialTube_right_inv (z : radialTubeSet U g D ε a) :
    radialTubeMapToSet U g D ε a hε ha hsource
      (radialTubeInverse U g D ε a hε ha hsource z)=z := by
  apply Subtype.ext
  apply Subtype.ext
  change D.χ (recombine two_le_five
    (a • (a⁻¹ • negPart two_le_five (D.χ.symm z.val.val)))
    ((Real.sqrt ((Real.sqrt (2*ε))^2+‖a • (a⁻¹ • negPart two_le_five (D.χ.symm z.val.val))‖^2)) •
      ((Real.sqrt ((Real.sqrt (2*ε))^2+‖negPart two_le_five (D.χ.symm z.val.val)‖^2))⁻¹ •
        posPart two_le_five (D.χ.symm z.val.val))))=z.val.val
  have hp : 0<Real.sqrt ((Real.sqrt (2*ε))^2+‖negPart two_le_five (D.χ.symm z.val.val)‖^2) := by
    have : 0<(Real.sqrt (2*ε))^2 := by positivity
    positivity
  rw [smul_smul,mul_inv_cancel₀ ha.ne',one_smul,smul_smul,mul_inv_cancel₀ hp.ne',
    one_smul,recombine_decompose,D.χ.right_inv z.property.1]

#print axioms radialTube_right_inv
end Poincare4D.ActualRadialReadNormalProduct
