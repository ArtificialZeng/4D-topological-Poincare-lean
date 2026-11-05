import ModelZeroCocoreAxisTarget

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.ActualModelZeroCocoreAxis

open DifferentialGeometry.Topology DifferentialGeometry.Topology.Handle DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment DifferentialGeometry.Topology.Morse.ManifoldCellAttachment
open ProperCobordism ProperJointHandles AllStrataCommonCut CommonEndCutProducer
open ProperMorseHandleCharts ProperMorseHandleAttachment
open ActualJointRoundingContract ActualAllStrataPairPasting ActualJointGlobalRegularFamily
open ControlledAllStrataAttachment ActualOriginalSelectedCellCollapse
open ActualNativeInteriorPair ActualBoundedEndPair EndRoundingSameCut
open ActualOriginalUpperLevelNormalProduct ActualInitialCocoreAxis ActualOriginalHandleBoundary
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

def axisRadius (ε r : ℝ) (s : unitInterval) : ℝ :=
  Real.sqrt ((1-(s:ℝ))*r^2+2*(s:ℝ)*ε)

theorem continuous_axisRadius (ε r : ℝ) : Continuous (axisRadius ε r) := by
  unfold axisRadius
  fun_prop

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ}
  {f₀ : P→ℝ} {f₁ : U→ℝ} {u v c ρ : ℝ} {N : Set (CappedCylinder (U:Set P))}
  {F : JointFamily U g f₀ f₁ u v N}

theorem actual_radius_sq (A : JointRoundings F c ρ)
    (p : InteriorAt (g:=g) (u:=u) (v:=v) c) :
    (A.qI p).r^2=(A.qI p).ε := by
  rw [(A.ratiosI p).2.1,(A.ratiosI p).1,div_pow,Real.sq_sqrt A.positive.le]
  ring

/-- All quantitative source-radius bounds come from the actual q/A fields. -/
theorem actual_axis_radius_bounds (A : JointRoundings F c ρ)
    (p : InteriorAt (g:=g) (u:=u) (v:=v) c) (s : unitInterval) :
    0<axisRadius (A.qI p).ε (A.qI p).r s ∧
      axisRadius (A.qI p).ε (A.qI p).r s≤Real.sqrt (2*(A.qI p).ε) ∧
      Real.sqrt (2*(A.qI p).ε)<(A.qI p).R₀ ∧ (A.qI p).R₀<(A.qI p).R₁ := by
  have he := (A.qI p).ε_pos
  have hr2 := actual_radius_sq A p
  have ht : (1-(s:ℝ))*(A.qI p).r^2+2*(s:ℝ)*(A.qI p).ε=
      (A.qI p).ε*(1+(s:ℝ)) := by rw [hr2];ring
  have hpos : 0<axisRadius (A.qI p).ε (A.qI p).r s := by
    rw [axisRadius,ht]
    exact Real.sqrt_pos.mpr (mul_pos he (by linarith [s.property.1]))
  have hle : axisRadius (A.qI p).ε (A.qI p).r s≤Real.sqrt (2*(A.qI p).ε) := by
    apply Real.sqrt_le_sqrt
    rw [ht]
    nlinarith [s.property.2]
  have houter : Real.sqrt (2*(A.qI p).ε)<(A.qI p).R₀ := by
    have hsq := Real.sq_sqrt (show 0≤2*(A.qI p).ε by positivity)
    have hbig := (A.qI p).big
    have hd := (A.qI p).δ_pos
    have hR := (A.qI p).R₀_nonneg
    have hs := Real.sqrt_nonneg (2*(A.qI p).ε)
    nlinarith [sq_nonneg (A.qI p).r]
  exact ⟨hpos,hle,houter,(A.qI p).R₀_R₁⟩

theorem actual_axis_radius_square (A : JointRoundings F c ρ)
    (p : InteriorAt (g:=g) (u:=u) (v:=v) c) (s : unitInterval) :
    (axisRadius (A.qI p).ε (A.qI p).r s)^2=
      (1-(s:ℝ))*(A.qI p).r^2+2*(s:ℝ)*(A.qI p).ε := by
  apply Real.sq_sqrt
  exact add_nonneg (mul_nonneg (sub_nonneg.mpr s.property.2) (sq_nonneg _))
    (mul_nonneg (mul_nonneg (by norm_num) s.property.1) (A.qI p).ε_pos.le)

theorem actual_axis_radius_zero (A : JointRoundings F c ρ)
    (p : InteriorAt (g:=g) (u:=u) (v:=v) c) :
    axisRadius (A.qI p).ε (A.qI p).r 0=(A.qI p).r := by
  change Real.sqrt ((1-(0:ℝ))*(A.qI p).r^2+2*0*(A.qI p).ε)=_
  simp only [sub_zero,one_mul,mul_zero,zero_mul,add_zero]
  exact Real.sqrt_sq (A.qI p).r_pos.le

theorem actual_axis_radius_one (A : JointRoundings F c ρ)
    (p : InteriorAt (g:=g) (u:=u) (v:=v) c) :
    axisRadius (A.qI p).ε (A.qI p).r 1=Real.sqrt (2*(A.qI p).ε) := by
  change Real.sqrt ((1-(1:ℝ))*(A.qI p).r^2+2*1*(A.qI p).ε)=_
  simp only [sub_self,zero_mul,zero_add,mul_one]

/-- The original canonical cast preserves every positive source angle. -/
def positiveDirection (F : JointFamily U g f₀ f₁ u v N)
    (p : InteriorAt (g:=g) (u:=u) (v:=v) c) (h₂ : F.interior.k p.val=2)
    (z : CoreSphere) : EuclideanSpace ℝ (Fin (5-F.interior.k p.val)) :=
  (selectedCellParameters F p h₂
    ((⟨0,by simp⟩:ClosedCell 2),closedPositiveSphere z)).2.val

theorem continuous_positiveDirection (F : JointFamily U g f₀ f₁ u v N)
    (p : InteriorAt (g:=g) (u:=u) (v:=v) c) (h₂ : F.interior.k p.val=2) :
    Continuous (positiveDirection F p h₂) := by
  have hb : Continuous (closedPositiveSphere : CoreSphere→ClosedCell 3) :=
    continuous_subtype_val.subtype_mk _
  exact continuous_subtype_val.comp (continuous_snd.comp
    ((selectedCellParameters F p h₂).continuous.comp (continuous_const.prodMk hb)))

private theorem cast_positive_norm (k : ℕ) (h : k=2) (z : CoreSphere) :
    ‖((handleIndexHomeomorph k h
      ((⟨0,by simp⟩:ClosedCell 2),closedPositiveSphere z)).2 :
        EuclideanSpace ℝ (Fin (5-k)))‖=1 := by
  subst k
  change ‖z.val‖=1
  exact norm_eq_of_mem_sphere z

theorem positiveDirection_norm (F : JointFamily U g f₀ f₁ u v N)
    (p : InteriorAt (g:=g) (u:=u) (v:=v) c) (h₂ : F.interior.k p.val=2)
    (z : CoreSphere) : ‖positiveDirection F p h₂ z‖=1 :=
  cast_positive_norm (F.interior.k p.val) h₂ z

def axisModelPoint (A : JointRoundings F c ρ)
    (p : InteriorAt (g:=g) (u:=u) (v:=v) c) (h₂ : F.interior.k p.val=2)
    (sz : unitInterval×CoreSphere) : MorseModel 5 :=
  recombine (F.interior.hk p.val) 0
    (axisRadius (A.qI p).ε (A.qI p).r sz.1 • positiveDirection F p h₂ sz.2)

theorem continuous_axisModelPoint (A : JointRoundings F c ρ)
    (p : InteriorAt (g:=g) (u:=u) (v:=v) c) (h₂ : F.interior.k p.val=2) :
    Continuous (axisModelPoint A p h₂) := by
  exact (continuous_recombine (F.interior.hk p.val)).comp
    (continuous_const.prodMk (((continuous_axisRadius _ _).comp continuous_fst).smul
      ((continuous_positiveDirection F p h₂).comp continuous_snd)))

theorem axisModelPoint_norm (A : JointRoundings F c ρ)
    (p : InteriorAt (g:=g) (u:=u) (v:=v) c) (h₂ : F.interior.k p.val=2)
    (sz : unitInterval×CoreSphere) :
    morseNorm 5 (axisModelPoint A p h₂ sz)=axisRadius (A.qI p).ε (A.qI p).r sz.1 := by
  have hr := (actual_axis_radius_bounds A p sz.1).1
  have hs : morseNorm 5 (axisModelPoint A p h₂ sz)^2=
      (axisRadius (A.qI p).ε (A.qI p).r sz.1)^2 := by
    rw [axisModelPoint,morseNorm_recombine_sq]
    simp only [norm_zero,zero_pow (by decide : 2≠0),zero_add,norm_smul,
      Real.norm_eq_abs,abs_of_pos hr,positiveDirection_norm,mul_one]
  have hn : 0≤morseNorm 5 (axisModelPoint A p h₂ sz) := norm_nonneg _
  nlinarith

theorem axisModelPoint_norm_lt_R0 (A : JointRoundings F c ρ)
    (p : InteriorAt (g:=g) (u:=u) (v:=v) c) (h₂ : F.interior.k p.val=2)
    (sz : unitInterval×CoreSphere) :
    morseNorm 5 (axisModelPoint A p h₂ sz)<(A.qI p).R₀ := by
  rw [axisModelPoint_norm]
  exact (actual_axis_radius_bounds A p sz.1).2.1.trans_lt
    (actual_axis_radius_bounds A p sz.1).2.2.1

theorem axisModelPoint_original_source (A : JointRoundings F c ρ)
    (p : InteriorAt (g:=g) (u:=u) (v:=v) c) (h₂ : F.interior.k p.val=2)
    (sz : unitInterval×CoreSphere) :
    axisModelPoint A p h₂ sz∈(F.interior.D p.val).χ.source := by
  apply (F.interior.D p.val).closedBall_subset_source
  exact ((axisModelPoint_norm_lt_R0 A p h₂ sz).trans
    ((A.qI p).R₀_R₁.trans (A.qI p).R₁_R₂)).le.trans
      ((A.qI p).R₂_le.trans (A.sameI p).2.2.2)

/-- A real continuous map, not a pointwise assignment packaged as geometry. -/
def modelZeroCocoreCurve (A : JointRoundings F c ρ)
    (p : InteriorAt (g:=g) (u:=u) (v:=v) c) (h₂ : F.interior.k p.val=2) :
    C(unitInterval×CoreSphere,CappedCylinder (U:Set P)) :=
  ⟨fun sz=>(F.interior.D p.val).χ (axisModelPoint A p h₂ sz),
    (F.interior.D p.val).χ.continuousOn.comp_continuous
      (continuous_axisModelPoint A p h₂) (axisModelPoint_original_source A p h₂)⟩

end Poincare4D.ActualModelZeroCocoreAxis
