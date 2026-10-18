import NativeInteriorFamilyFields

noncomputable section
set_option autoImplicit false
open Set Filter Topology TopologicalSpace Function Manifold
open scoped Manifold ContDiff Classical
namespace Poincare4D.NativeComparisonTransport

variable {E H X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace X] [ChartedSpace H X]
  (I : ModelWithCorners ℝ E H) [IsManifold I ∞ X]

/-- A spatial field extends to the product with parameter with zero time
component; this uses the actual tangent bundle product equivalence. -/
theorem zero_time_lift_smoothOn
    (V : (x:X)→TangentSpace I x) (O : Set X) (hO : IsOpen O)
    (hV : ContMDiffOn I I.tangent ∞ (fun x=>(⟨x,V x⟩ : TangentBundle I X)) O) :
    ContMDiffOn (I.prod 𝓘(ℝ,ℝ)) (I.prod 𝓘(ℝ,ℝ)).tangent ∞
      (fun z:X×ℝ=>(⟨z,(V z.1,0)⟩ : TangentBundle (I.prod 𝓘(ℝ,ℝ)) (X×ℝ)))
      (O ×ˢ univ) := by
  intro z hz
  exact ((contMDiff_equivTangentBundleProd_symm (I:=I) (I':=𝓘(ℝ,ℝ))
    (n:=∞)).contMDiffAt.comp z
      (((hV.contMDiffAt (hO.mem_nhds hz.1)).comp z contMDiffAt_fst).prodMk
        ((Bundle.contMDiff_zeroSection (IB:=𝓘(ℝ,ℝ)) ℝ
          (TangentSpace 𝓘(ℝ,ℝ))).contMDiffAt.comp z contMDiffAt_snd))).contMDiffWithinAt

omit [IsManifold I ∞ X] in
/-- Spatial constants, including the actual comparison's parameter shift,
do not change the rate of a native field. -/
theorem spatial_rate_of_shift
    (F : X×ℝ→ℝ) (g : X→ℝ) (hg : ContMDiff I 𝓘(ℝ,ℝ) ∞ g)
    (O : Set X) (hO : IsOpen O) (A : ℝ→ℝ)
    (hshift : ∀s, EqOn (fun x=>F (x,s)) (fun x=>g x+A s) O)
    (z : X×ℝ) (hz : z.1∈O) (v : TangentSpace I z.1) :
    (mfderiv I 𝓘(ℝ,ℝ) (fun x=>F (x,z.2)) z.1 v : ℝ)=
      mfderiv I 𝓘(ℝ,ℝ) g z.1 v := by
  have heq : (fun x=>F (x,z.2)) =ᶠ[𝓝 z.1] (fun x=>g x+A z.2) :=
    Filter.eventuallyEq_of_mem (hO.mem_nhds hz) (fun x hx=>hshift z.2 hx)
  have hd := mfderiv_add (hg.mdifferentiableAt (x:=z.1) (by simp))
    (mdifferentiableAt_const (I:=I) (I':=𝓘(ℝ,ℝ)) (c:=A z.2))
  have hv := congrArg (fun L:E→L[ℝ]ℝ=>L v) hd
  have hz' : NormedSpace.fromTangentSpace (A z.2)
      (mfderiv I 𝓘(ℝ,ℝ) (fun _:X=>A z.2) z.1 v)=0 := by
    rw [mfderiv_const]
    rfl
  have hv' : (mfderiv I 𝓘(ℝ,ℝ) (fun x=>g x+A z.2) z.1 v : ℝ)=
      NormedSpace.fromTangentSpace (g z.1) (mfderiv I 𝓘(ℝ,ℝ) g z.1 v)+
        NormedSpace.fromTangentSpace (A z.2)
          (mfderiv I 𝓘(ℝ,ℝ) (fun _:X=>A z.2) z.1 v) := hv
  rw [hz',add_zero] at hv'
  exact (congrArg (fun L:E→L[ℝ]ℝ=>L v) heq.mfderiv_eq).trans hv'


/-- A local original horizontal field is a genuine local spatial family on
its full W-neighborhood, for every parameter, when the proved collar formula
has only a parameter-dependent spatial constant. -/
theorem lift_local_shift_field
    (F : X×ℝ→ℝ) (g height : X→ℝ)
    (hg : ContMDiff I 𝓘(ℝ,ℝ) ∞ g)
    (N : Set X) (hN : IsOpen N) (A : ℝ→ℝ)
    (hshift : ∀s,EqOn (fun x=>F (x,s)) (fun x=>g x+A s) N)
    (O : Set X) (hO : IsOpen O) (hON : O⊆N)
    (V : (x:X)→TangentSpace I x)
    (hV : ContMDiffOn I I.tangent ∞ (fun x=>(⟨x,V x⟩ : TangentBundle I X)) O)
    (hr : ∀x∈O,(mfderiv I 𝓘(ℝ,ℝ) g x (V x) : ℝ)=-1)
    (ht : ∀x∈O,(mfderiv I 𝓘(ℝ,ℝ) height x (V x) : ℝ)=0) :
    ∃Z:(z:X×ℝ)→TangentSpace (I.prod 𝓘(ℝ,ℝ)) z,
      ContMDiffOn (I.prod 𝓘(ℝ,ℝ)) (I.prod 𝓘(ℝ,ℝ)).tangent ∞
        (fun z=>(⟨z,Z z⟩ : TangentBundle (I.prod 𝓘(ℝ,ℝ)) (X×ℝ))) (O ×ˢ univ) ∧
      (∀z∈O ×ˢ univ,(Z z).2=0) ∧
      (∀z∈O ×ˢ univ,(mfderiv I 𝓘(ℝ,ℝ) (fun x=>F (x,z.2)) z.1 (Z z).1 : ℝ)=-1) ∧
      ∀z∈O ×ˢ univ,(mfderiv I 𝓘(ℝ,ℝ) height z.1 (Z z).1 : ℝ)=0 := by
  refine ⟨fun z=>(V z.1,0),zero_time_lift_smoothOn I V O hO hV,
    fun _ _=>rfl,?_,fun z hz=>ht z.1 hz.1⟩
  intro z hz
  exact (spatial_rate_of_shift I F g hg N hN A hshift z (hON hz.1) (V z.1)).trans
    (hr z.1 hz.1)
end Poincare4D.NativeComparisonTransport
