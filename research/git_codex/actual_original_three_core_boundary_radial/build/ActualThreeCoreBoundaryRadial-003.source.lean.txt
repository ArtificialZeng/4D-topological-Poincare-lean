import ThreeCoreChartGeometry

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualOriginalThreeCoreBoundaryRadial
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Handle DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.ManifoldCellAttachment
open ProperCobordism ProperJointHandles AllStrataCommonCut CommonEndCutProducer
open ProperMorseHandleCharts ProperMorseHandleAttachment OriginalSmoothSphereTubes ActualOriginalHandleBoundary
attribute [local instance] CappedBoundary.cappedChartedSpace TopologicalSpace.Opens.instChartedSpace

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P] [T2Space P]
  {U : Opens P} {g : CappedCylinder (U : Set P) → ℝ}
  {f₀ : P → ℝ} {f₁ : U → ℝ} {u v c ε : ℝ}
  {N : Set (CappedCylinder (U : Set P))}

omit [T2Space P] in
theorem cut_delta_lt_three_height (F : JointFamily U g f₀ f₁ u v N)
    (T : CutFamily F c ε) (p : InteriorAt (g:=g) (u:=u) (v:=v) c)
    (h₃ : F.interior.k p.val=3) :
    T.δ<handleHeight (indexThreeChart (F.interior.D p.val) h₃) := by
  have h := (T.d (.inl p)).δ_small
  rw [T.δ_eq,cutData_three_height F T p h₃] at h
  have hp : 0<handleHeight (indexThreeChart (F.interior.D p.val) h₃) := by
    rw [←cutData_three_height F T p h₃]
    exact (T.d (.inl p)).E_pos
  exact h.trans (half_lt_self hp)

def cutBoundaryMap (F : JointFamily U g f₀ f₁ u v N)
    (T : CutFamily F c ε) (p : InteriorAt (g:=g) (u:=u) (v:=v) c)
    (h₃ : F.interior.k p.val=3) : C(CoreSphere,T.lowerSet) where
  toFun z := ⟨handleCore (indexThreeChart (F.interior.D p.val) h₃)
    (scaledCore (T.d (.inl p)) (source3BoundaryParam z)),
    (cutCoreBoundary_value F T p h₃ z).le⟩
  continuous_toFun := by
    have hc := (radialSource (T.d (.inl p))).continuous.comp
      ((continuous_const : Continuous (fun _ : CoreSphere => (0 : unitInterval))).prodMk continuous_id)
    have hsource : Continuous (fun z : CoreSphere =>
        scaledCore (T.d (.inl p)) (source3BoundaryParam z)) :=
      hc.congr (radialSource_zero (T.d (.inl p)))
    exact ((isClosedEmbedding_handleCore (indexThreeChart (F.interior.D p.val) h₃)).continuous.comp
      hsource).subtype_mk _

theorem oldBoundary_mem_lower (F : JointFamily U g f₀ f₁ u v N)
    (T : CutFamily F c ε) (p : InteriorAt (g:=g) (u:=u) (v:=v) c)
    (h₃ : F.interior.k p.val=3) (z : CoreSphere) :
    (actualAttaching (indexThreeChart (F.interior.D p.val) h₃) z).val∈T.lowerSet := by
  change g (actualAttaching (indexThreeChart (F.interior.D p.val) h₃) z).val≤c-T.δ
  exact (oldAttaching_value F p h₃ z).le.trans
    (sub_le_sub_left (cut_delta_lt_three_height F T p h₃).le c)

def oldBoundaryMap (F : JointFamily U g f₀ f₁ u v N)
    (T : CutFamily F c ε) (p : InteriorAt (g:=g) (u:=u) (v:=v) c)
    (h₃ : F.interior.k p.val=3) : C(CoreSphere,T.lowerSet) where
  toFun z := ⟨(actualAttaching (indexThreeChart (F.interior.D p.val) h₃) z).val,
    oldBoundary_mem_lower F T p h₃ z⟩
  continuous_toFun := (continuous_subtype_val.comp
    (actualAttaching (indexThreeChart (F.interior.D p.val) h₃)).continuous).subtype_mk _

omit [T2Space P] in
theorem radialPhysical_value (F : JointFamily U g f₀ f₁ u v N)
    (T : CutFamily F c ε) (p : InteriorAt (g:=g) (u:=u) (v:=v) c)
    (h₃ : F.interior.k p.val=3) (s : unitInterval) (z : CoreSphere) :
    g (handleCore (indexThreeChart (F.interior.D p.val) h₃)
      (radialSource (T.d (.inl p)) (s,z)))=
      c-handleHeight (indexThreeChart (F.interior.D p.val) h₃)*(coreRadius (T.d (.inl p)) s)^2 := by
  rw [handleCore_value (indexThreeChart (F.interior.D p.val) h₃)
    (radialSource (T.d (.inl p)) (s,z)),radialSource_norm]
  exact congrArg (fun r : ℝ =>
    r-handleHeight (indexThreeChart (F.interior.D p.val) h₃)*(coreRadius (T.d (.inl p)) s)^2)
    p.property

omit [T2Space P] in
theorem radialPhysical_mem_lower (F : JointFamily U g f₀ f₁ u v N)
    (T : CutFamily F c ε) (p : InteriorAt (g:=g) (u:=u) (v:=v) c)
    (h₃ : F.interior.k p.val=3) (s : unitInterval) (z : CoreSphere) :
    handleCore (indexThreeChart (F.interior.D p.val) h₃)
      (radialSource (T.d (.inl p)) (s,z))∈T.lowerSet := by
  change g (handleCore (indexThreeChart (F.interior.D p.val) h₃)
    (radialSource (T.d (.inl p)) (s,z)))≤c-T.δ
  rw [radialPhysical_value F T p h₃ s z]
  let d := T.d (.inl p)
  have hsquare : (coreAlpha d)^2≤(coreRadius d s)^2 :=
    (sq_le_sq₀ (coreAlpha_pos_lt_one d).1.le (coreRadius_bounds d s).2.2.le).mpr
      (coreRadius_bounds d s).1
  have hm := mul_le_mul_of_nonneg_left hsquare d.E_pos.le
  rw [coreAlpha_square] at hm
  rw [←cutData_three_height F T p h₃]
  have hd : d.δ=T.δ := T.δ_eq (.inl p)
  change c-d.E*(coreRadius d s)^2≤c-T.δ
  linarith

/-- A real homotopy in the SAME literal lower sublevel, with fixed angular
parameter and the original old-chart radial trajectory at every time. -/
def actualBoundaryRadialHomotopy (F : JointFamily U g f₀ f₁ u v N)
    (T : CutFamily F c ε) (p : InteriorAt (g:=g) (u:=u) (v:=v) c)
    (h₃ : F.interior.k p.val=3) :
    (cutBoundaryMap F T p h₃).Homotopy (oldBoundaryMap F T p h₃) where
  toContinuousMap := {
    toFun z := ⟨handleCore (indexThreeChart (F.interior.D p.val) h₃)
      (radialSource (T.d (.inl p)) z),radialPhysical_mem_lower F T p h₃ z.1 z.2⟩
    continuous_toFun := ((isClosedEmbedding_handleCore _).continuous.comp
      (radialSource (T.d (.inl p))).continuous).subtype_mk _ }
  map_zero_left := by
    intro z
    apply Subtype.ext
    change handleCore _ (radialSource (T.d (.inl p)) (0,z))=
      handleCore _ (scaledCore (T.d (.inl p)) (source3BoundaryParam z))
    rw [radialSource_zero]
  map_one_left := by
    intro z
    apply Subtype.ext
    change handleCore _ (radialSource (T.d (.inl p)) (1,z))=
      (actualAttaching (indexThreeChart (F.interior.D p.val) h₃) z).val
    rw [radialSource_one,oldAttaching_core_point]

theorem threeCoreBoundaryRadialProperty_holds (F : JointFamily U g f₀ f₁ u v N)
    (T : CutFamily F c ε) (p : InteriorAt (g:=g) (u:=u) (v:=v) c)
    (h₃ : F.interior.k p.val=3) : threeCoreBoundaryRadialProperty F T p h₃ := by
  dsimp only [threeCoreBoundaryRadialProperty]
  rw [←cutData_three_alpha F T p h₃]
  refine ⟨(coreAlpha_pos_lt_one _).1,(coreAlpha_pos_lt_one _).2,
    cutBoundaryMap F T p h₃,oldBoundaryMap F T p h₃,?_,?_,?_,?_,
    radialSource (T.d (.inl p)),?_,?_,?_,?_,actualBoundaryRadialHomotopy F T p h₃,?_,?_,?_,?_,?_⟩
  · intro z
    exact (cutCore_point F T p h₃ (source3BoundaryParam z)).symm
  · intro z
    rfl
  · intro z
    exact cutCoreBoundary_value F T p h₃ z
  · intro z
    exact oldAttaching_value F p h₃ z
  · intro s z
    rfl
  · exact coreRadius_bounds (T.d (.inl p))
  · intro z
    exact congrArg Subtype.val (radialSource_zero (T.d (.inl p)) z)
  · exact radialSource_one (T.d (.inl p))
  · intro s z
    rfl
  · exact radialPhysical_value F T p h₃
  · exact (actualBoundaryRadialHomotopy F T p h₃).map_zero_left
  · exact (actualBoundaryRadialHomotopy F T p h₃).map_one_left
  · intro s z
    exact wholeCore_not_original_ends F p h₃ (radialSource (T.d (.inl p)) (s,z))

#print axioms cut_delta_lt_three_height
#print axioms cutBoundaryMap
#print axioms oldBoundary_mem_lower
#print axioms oldBoundaryMap
#print axioms radialPhysical_value
#print axioms radialPhysical_mem_lower
#print axioms actualBoundaryRadialHomotopy
#print axioms threeCoreBoundaryRadialProperty_holds
end Poincare4D.ActualOriginalThreeCoreBoundaryRadial
