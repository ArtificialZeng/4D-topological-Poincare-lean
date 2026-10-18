import Poincare4D.Freedman.Casson.FiniteCancellation.OuterTorusThickening

/-! The enlarged torus's complete normal interior is ambient-open. Angular
charts keep the original longitude and include the old CLOSED normal rim. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1000000
namespace Poincare4D.CassonOuterShrink
open Set Metric Topology
open DifferentialGeometry.Topology GlobalSelfPlumbing
open Round7PageChartFromCoordinates Round7OuterBoundaryHalfPlane

private def complexPart (y : E3) : Plane := ⟨y 1,y 2⟩

private theorem continuous_complexPart : Continuous complexPart := by
  have h : Continuous (fun y : E3=>(y 1:Plane)+Complex.I*(y 2:Plane)) := by fun_prop
  convert h using 1
  funext y
  apply Complex.ext <;> simp [complexPart]

private def outerCylinder (a : ℝ) : Set E3 :=
  {y | a-1<y 0 ∧ y 0<a+1 ∧ ‖complexPart y‖<2*normalRadius}

private theorem isOpen_outerCylinder (a : ℝ) : IsOpen (outerCylinder a) := by
  have h0 : Continuous (fun y : E3=>y 0) := by fun_prop
  exact (isOpen_lt continuous_const h0).inter
    ((isOpen_lt h0 continuous_const).inter (isOpen_lt continuous_complexPart.norm continuous_const))

private def cylinderParameter (a : ℝ) : C(outerCylinder a,ThickTorus) :=
  ⟨fun y=>(baseAngle (y.val 0),⟨complexPart y.val,mem_closedBall_zero_iff.mpr y.property.2.2.le⟩),
    (continuous_baseAngle.comp (by fun_prop)).prodMk
      ((continuous_complexPart.comp continuous_subtype_val).subtype_mk _)⟩

private theorem injective_cylinderParameter (a : ℝ) : Function.Injective (cylinderParameter a) := by
  intro x y h
  have hz := congrArg (fun p : ThickTorus=>(p.1:Plane)) h
  change (3:ℝ) • (Circle.exp (x.val 0):Plane)=3 • (Circle.exp (y.val 0):Plane) at hz
  have he : Circle.exp (x.val 0)=Circle.exp (y.val 0) := Subtype.ext
    ((smul_right_injective Plane (by norm_num : (3:ℝ)≠0)) hz)
  have ha : x.val 0=y.val 0 := Circle.exp_injOn_Icc (a:=a-1) (b:=a+1)
    (by linarith [Real.two_le_pi]) ⟨x.property.1.le,x.property.2.1.le⟩
      ⟨y.property.1.le,y.property.2.1.le⟩ he
  have hw := congrArg (fun p : ThickTorus=>(p.2:Plane)) h
  apply Subtype.ext
  ext i
  fin_cases i
  · exact ha
  · exact congrArg Complex.re hw
  · exact congrArg Complex.im hw

/-- All strict normal points, including every point of the original closed
torus, are interior points of the enlarged image in the original S3. -/
theorem thickOuter_mem_interior (sign : Fin 1→Bool) (p : ThickTorus)
    (hp : ‖(p.2:Plane)‖<2*normalRadius) :
    thickOuter sign p∈interior (range (thickOuter sign)) := by
  obtain ⟨a,ha⟩ := baseAngle_surjective p.1
  let y : E3 := WithLp.toLp 2 ![a,(p.2:Plane).re,(p.2:Plane).im]
  have hyc : complexPart y=(p.2:Plane) := by apply Complex.ext <;> rfl
  have hy : y∈outerCylinder a := by
    change a-1<a ∧ a<a+1 ∧ ‖complexPart y‖<2*normalRadius
    rw [hyc]
    exact ⟨by linarith,by linarith,hp⟩
  let f : C(outerCylinder a,S3) := (thickOuter sign).comp (cylinderParameter a)
  have hi : Function.Injective f :=
    (isClosedEmbedding_thickOuter sign).injective.comp (injective_cylinderParameter a)
  have ho : IsOpen (range f) := (openEmbedding (isOpen_outerCylinder a) f hi).isOpen_range
  apply interior_maximal (by rintro _ ⟨q,rfl⟩; exact ⟨cylinderParameter a q,rfl⟩) ho
  refine ⟨⟨y,hy⟩,congrArg (thickOuter sign) ?_⟩
  exact Prod.ext ha (Subtype.ext hyc)

theorem thickOuter_frontier_norm (sign : Fin 1→Bool) (p : ThickTorus)
    (hp : thickOuter sign p∈frontier (range (thickOuter sign))) :
    ‖(p.2:Plane)‖=2*normalRadius := by
  apply le_antisymm (mem_closedBall_zero_iff.mp p.2.property)
  exact le_of_not_gt (fun h=>hp.2 (thickOuter_mem_interior sign p h))

end Poincare4D.CassonOuterShrink
