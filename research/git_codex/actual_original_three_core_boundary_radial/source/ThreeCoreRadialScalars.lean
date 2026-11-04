import ThreeCoreBoundaryRadialTarget

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Classical
namespace Poincare4D.ActualOriginalThreeCoreBoundaryRadial
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Handle
open ProperCobordism AllStrataCommonCut CommonEndCutProducer ActualOriginalHandleBoundary

def coreAlpha (d : CutData) : ℝ := Real.sqrt (d.δ/d.E)

theorem coreAlpha_pos_lt_one (d : CutData) : 0<coreAlpha d ∧ coreAlpha d<1 := by
  have hratio : 0<d.δ/d.E := div_pos d.δ_pos d.E_pos
  have hsmall : d.δ/d.E<1 := (div_lt_one d.E_pos).mpr
    (d.δ_small.trans (half_lt_self d.E_pos))
  have hsquare : (coreAlpha d)^2=d.δ/d.E := Real.sq_sqrt hratio.le
  constructor
  · exact Real.sqrt_pos.mpr hratio
  · have hn : 0≤coreAlpha d := Real.sqrt_nonneg _
    nlinarith

theorem coreAlpha_square (d : CutData) : d.E*(coreAlpha d)^2=d.δ := by
  rw [show (coreAlpha d)^2=d.δ/d.E from Real.sq_sqrt (div_pos d.δ_pos d.E_pos).le]
  field_simp [d.E_pos.ne']

def coreRadius (d : CutData) (s : unitInterval) : ℝ := (1-(s:ℝ))*coreAlpha d+(s:ℝ)

theorem coreRadius_bounds (d : CutData) (s : unitInterval) :
    coreAlpha d≤coreRadius d s ∧ coreRadius d s≤1 ∧ 0<coreRadius d s := by
  obtain ⟨ha,ha1⟩ := coreAlpha_pos_lt_one d
  have hs0 := s.property.1
  have hs1 := s.property.2
  have hlo : coreAlpha d≤coreRadius d s := by dsimp [coreRadius]; nlinarith
  exact ⟨hlo,by dsimp [coreRadius]; nlinarith,ha.trans_le hlo⟩

theorem source3BoundaryParam_value (z : CoreSphere) : (source3BoundaryParam z).val=z.val := rfl

theorem source3_vector_norm (z : CoreSphere) : ‖z.val‖=1 := by
  simpa only [Metric.mem_sphere,dist_zero_right] using z.property

def scaledCore (d : CutData) (q : CoreDisk) : CoreDisk :=
  ⟨coreAlpha d • q.val,by
    obtain ⟨ha,ha1⟩ := coreAlpha_pos_lt_one d
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos ha]
    exact (mul_le_mul_of_nonneg_left q.property ha.le).trans
      (by simpa only [mul_one] using ha1.le)⟩

def radialSource (d : CutData) : C(unitInterval × CoreSphere,CoreDisk) where
  toFun z := ⟨coreRadius d z.1 • z.2.val,by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (coreRadius_bounds d z.1).2.2,
      source3_vector_norm,mul_one]
    exact (coreRadius_bounds d z.1).2.1⟩
  continuous_toFun := by
    have hr : Continuous (fun z : unitInterval × CoreSphere => coreRadius d z.1) := by
      unfold coreRadius
      fun_prop
    exact (hr.smul (continuous_subtype_val.comp continuous_snd)).subtype_mk _

theorem radialSource_value (d : CutData) (s : unitInterval) (z : CoreSphere) :
    (radialSource d (s,z)).val=coreRadius d s • z.val := rfl

theorem radialSource_zero (d : CutData) (z : CoreSphere) :
    radialSource d (0,z)=scaledCore d (source3BoundaryParam z) := by
  apply Subtype.ext
  change coreRadius d 0 • z.val=coreAlpha d • z.val
  simp only [coreRadius,Set.Icc.coe_zero,sub_zero,one_mul,add_zero]

theorem radialSource_one (d : CutData) (z : CoreSphere) :
    radialSource d (1,z)=source3BoundaryParam z := by
  apply Subtype.ext
  change coreRadius d 1 • z.val=z.val
  simp only [coreRadius,Set.Icc.coe_one,sub_self,zero_mul,zero_add,one_smul]

theorem radialSource_norm (d : CutData) (s : unitInterval) (z : CoreSphere) :
    ‖(radialSource d (s,z)).val‖=coreRadius d s := by
  rw [radialSource_value,norm_smul,Real.norm_eq_abs,
    abs_of_pos (coreRadius_bounds d s).2.2,source3_vector_norm,mul_one]

theorem factor_core (d : CutData) (q : CoreDisk) :
    factor d ((q,closedCellCenter 2),0)=coreAlpha d := by
  unfold factor coreAlpha
  congr 1
  simp only [closedCellCenter,smul_zero,norm_zero,zero_pow (by decide : 2≠0),mul_zero,
    Set.Icc.coe_zero,add_zero]
  field_simp [d.E_pos.ne']

theorem interiorParameters_core (d : CutData) (q : CoreDisk) :
    interiorParameters (n:=5) (k:=3) d (q,closedCellCenter 2)=
      (scaledCore d q,closedCellCenter 2) := by
  apply Prod.ext
  · apply Subtype.ext
    change factor d ((q,closedCellCenter 2),0) • q.val=coreAlpha d • q.val
    rw [factor_core]
  · apply Subtype.ext
    change d.s • (0 : EuclideanSpace ℝ (Fin 2))=0
    exact smul_zero _

#print axioms coreAlpha
#print axioms coreAlpha_pos_lt_one
#print axioms coreAlpha_square
#print axioms coreRadius
#print axioms coreRadius_bounds
#print axioms source3BoundaryParam_value
#print axioms source3_vector_norm
#print axioms scaledCore
#print axioms radialSource
#print axioms radialSource_value
#print axioms radialSource_zero
#print axioms radialSource_one
#print axioms radialSource_norm
#print axioms factor_core
#print axioms interiorParameters_core
end Poincare4D.ActualOriginalThreeCoreBoundaryRadial
