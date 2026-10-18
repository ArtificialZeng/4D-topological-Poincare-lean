import CappedComparisonFamilyField

noncomputable section
set_option autoImplicit false
open Set Filter Topology TopologicalSpace Function Manifold
open scoped Manifold ContDiff Classical
namespace Poincare4D.NativeComparisonTransport

/-- The actual parameter derivative, in any native model including boundary. -/
theorem parameter_rate
    {E H X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace X] [ChartedSpace H X]
    (I : ModelWithCorners ℝ E H)
    (F : X×ℝ→ℝ) (hF : ContMDiff (I.prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,ℝ) ∞ F)
    (z : X×ℝ) (A : ℝ) (hA : HasDerivAt (fun s=>F (z.1,s)) A z.2) :
    (mfderiv (I.prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,ℝ) F z (0,1) : ℝ)=A := by
  have hc := mfderiv_comp z.2 (hF.mdifferentiableAt (by simp))
    ((mdifferentiableAt_const (I:=𝓘(ℝ,ℝ)) (I':=I) (c:=z.1)).prodMk
      (mdifferentiableAt_id (I:=𝓘(ℝ,ℝ))))
  have hv : mfderiv 𝓘(ℝ,ℝ) (I.prod 𝓘(ℝ,ℝ)) (fun s:ℝ=>(z.1,s)) z.2 1=(0,1) := by
    erw [mfderiv_prodMk mdifferentiableAt_const mdifferentiableAt_id,
      mfderiv_const,mfderiv_id]
    rfl
  have hh := congrArg (fun L:ℝ→L[ℝ]ℝ=>L 1) hc
  change (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) (fun s=>F (z.1,s)) z.2 1 : ℝ)=
    mfderiv (I.prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,ℝ) F z
      (mfderiv 𝓘(ℝ,ℝ) (I.prod 𝓘(ℝ,ℝ)) (fun s:ℝ=>(z.1,s)) z.2 1) at hh
  rw [hv] at hh
  apply hh.symm.trans
  rw [mfderiv_eq_fderiv,hA.hasFDerivAt.fderiv]
  change (1:ℝ)*A=A
  exact one_mul A

/-- The joint differential splits into its spatial rate and actual parameter
rate, without an atlas change or boundaryless hypothesis. -/
theorem joint_rate
    {E H X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace X] [ChartedSpace H X]
    (I : ModelWithCorners ℝ E H)
    (F : X×ℝ→ℝ) (hF : ContMDiff (I.prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,ℝ) ∞ F)
    (z : X×ℝ) (A : ℝ) (hA : HasDerivAt (fun s=>F (z.1,s)) A z.2)
    (v : TangentSpace I z.1) (t : ℝ) :
    (mfderiv (I.prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,ℝ) F z (v,t) : ℝ)=
      NormedSpace.fromTangentSpace (F z)
        (mfderiv I 𝓘(ℝ,ℝ) (fun x=>F (x,z.2)) z.1 v)+t*A := by
  let L : E×ℝ→L[ℝ]ℝ := mfderiv (I.prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,ℝ) F z
  let w : E := v
  have he : (w,t)=(w,0)+t • ((0,1):E×ℝ) := by
    apply Prod.ext <;> simp
  change L (w,t)=_
  rw [he,map_add,map_smul,smul_eq_mul]
  exact congrArg₂ (fun a b:ℝ=>a+t*b) (spatial_rate I F hF z v)
    (parameter_rate I F hF z A hA)

open DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.ManifoldCellAttachment
open ProperCobordism BoundaryCompatibleSeed NativeCriticalAttachment ProperMorseHandleCharts
variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
attribute [local instance] CappedBoundary.cappedChartedSpace TopologicalSpace.Opens.instChartedSpace
variable (U : Opens P)
private local instance chartedCap : ChartedSpace Euclidean4 U :=
  TopologicalSpace.Opens.instChartedSpace (s:=U)

omit [T2Space P] in
/-- The actual comparison's time derivative is independent of time, and is
computed from the unchanged g and the constructed rounded function. -/
theorem comparison_parameter_derivative
    {g : CappedCylinder (U:Set P)→ℝ} {k : ℕ} {hk : k≤5} {c a : ℝ}
    (D : MorseChart 5 k hk c fiveModel g) (q : RoundingData D a)
    (x : CappedCylinder (U:Set P)) (s : ℝ) :
    HasDerivAt (fun t=>comparisonFamily D q t x) (g x-roundedFunction D q x-q.ε) s := by
  have he : (fun t=>comparisonFamily D q t x)=
      (fun t=>roundedFunction D q x-c+t*(g x-roundedFunction D q x-q.ε)) := by
    funext t
    dsimp [comparisonFamily]
    ring
  rw [he]
  have hh := (hasDerivAt_const s (roundedFunction D q x-c)).add
    ((hasDerivAt_id s).mul_const (g x-roundedFunction D q x-q.ε))
  convert hh using 1
  · funext t
    dsimp only [Pi.add_apply,id_eq]
  · ring
end Poincare4D.NativeComparisonTransport
