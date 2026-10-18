import ActualJointSlabHandles
import DifferentialGeometry.Topology.Morse.RegularLevel.VectorField
import DifferentialGeometry.Topology.Manifold.OpenSubtypeDiffeomorph
import DifferentialGeometry.Topology.Manifold.InteriorCoordinates
import DifferentialGeometry.Topology.VectorField.Transport

noncomputable section
set_option autoImplicit false
open Set Filter Topology TopologicalSpace Function Manifold
open scoped Manifold ContDiff Classical
namespace Poincare4D.RegularSlabFields
open DifferentialGeometry.Topology.Morse

section Horizontal
variable {P : Type*} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold (𝓘(ℝ,Euclidean4)) ∞ P]

/-- The literal zero-normal lift in the native product atlas, including both
endpoints of the interval. -/
def horizontalLift (V : (x:P)→TangentSpace (𝓘(ℝ,Euclidean4)) x)
    (q : P×unitInterval) :
    TangentSpace ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) q := (V q.1,0)

private theorem horizontalLift_smoothAt
    (V : (x:P)→TangentSpace (𝓘(ℝ,Euclidean4)) x) (q : P×unitInterval)
    (hV : ContMDiffAt (𝓘(ℝ,Euclidean4)) (𝓘(ℝ,Euclidean4)).tangent ∞
      (fun x=>(⟨x,V x⟩ : TangentBundle (𝓘(ℝ,Euclidean4)) P)) q.1) :
    ContMDiffAt ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1))
      (((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)).tangent) ∞
      (fun q=>(⟨q,horizontalLift V q⟩ :
        TangentBundle ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) (P×unitInterval))) q := by
  exact (contMDiff_equivTangentBundleProd_symm (I:=𝓘(ℝ,Euclidean4)) (I':=𝓡∂ 1)
    (n:=∞)).contMDiffAt.comp q
      ((hV.comp q contMDiffAt_fst).prodMk
        ((Bundle.contMDiff_zeroSection (IB:=𝓡∂ 1) ℝ (TangentSpace (𝓡∂ 1))).contMDiffAt.comp q contMDiffAt_snd))

omit [IsManifold (𝓘(ℝ,Euclidean4)) ∞ P] in
private theorem horizontalLift_value (f : P→ℝ)
    (hf : ContMDiff (𝓘(ℝ,Euclidean4)) 𝓘(ℝ,ℝ) ∞ f)
    (V : (x:P)→TangentSpace (𝓘(ℝ,Euclidean4)) x)
    (r : unitInterval→ℝ) (hr : ContMDiff (𝓡∂ 1) 𝓘(ℝ,ℝ) ∞ r)
    (q : P×unitInterval) :
    NormedSpace.fromTangentSpace (f q.1+r q.2)
      (mfderiv ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) 𝓘(ℝ,ℝ)
        (fun z : P×unitInterval=>f z.1+r z.2) q (horizontalLift V q)) =
      NormedSpace.fromTangentSpace (f q.1)
        (mfderiv (𝓘(ℝ,Euclidean4)) 𝓘(ℝ,ℝ) f q.1 (V q.1)) := by
  have hfst : MDifferentiableAt ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) 𝓘(ℝ,ℝ)
      (fun z : P×unitInterval=>f z.1) q :=
    (hf.comp contMDiff_fst).mdifferentiableAt (by simp)
  have hsnd : MDifferentiableAt ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) 𝓘(ℝ,ℝ)
      (fun z : P×unitInterval=>r z.2) q :=
    (hr.comp contMDiff_snd).mdifferentiableAt (by simp)
  have hadd := congrArg
    (fun A : TangentSpace ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) q →L[ℝ] ℝ =>
      A (horizontalLift V q)) (mfderiv_add hfst hsnd)
  have hcompf := congrArg
    (fun A : TangentSpace ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) q →L[ℝ] ℝ =>
      A (horizontalLift V q))
    (mfderiv_comp q (hf.mdifferentiableAt (by simp))
      (mdifferentiableAt_fst (I:=𝓘(ℝ,Euclidean4)) (I':=𝓡∂ 1)))
  have hcompr := congrArg
    (fun A : TangentSpace ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) q →L[ℝ] ℝ =>
      A (horizontalLift V q))
    (mfderiv_comp q (hr.mdifferentiableAt (by simp))
      (mdifferentiableAt_snd (I:=𝓘(ℝ,Euclidean4)) (I':=𝓡∂ 1)))
  have hfval : (mfderiv ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) 𝓘(ℝ,ℝ)
      (fun z : P×unitInterval=>f z.1) q (horizontalLift V q) : ℝ) =
      (mfderiv (𝓘(ℝ,Euclidean4)) 𝓘(ℝ,ℝ) f q.1 (V q.1) : ℝ) := by
    convert! hcompf using 1
    simp only [mfderiv_fst]
    rfl
  have hrval : (mfderiv ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) 𝓘(ℝ,ℝ)
      (fun z : P×unitInterval=>r z.2) q (horizontalLift V q) : ℝ) = 0 := by
    have hc : (mfderiv ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) 𝓘(ℝ,ℝ)
        (fun z : P×unitInterval=>r z.2) q (horizontalLift V q) : ℝ) =
        (mfderiv (𝓡∂ 1) 𝓘(ℝ,ℝ) r q.2 0 : ℝ) := by
      convert! hcompr using 1
      simp only [mfderiv_snd]
      rfl
    exact hc.trans (map_zero _)
  exact hadd.trans ((congrArg₂ (fun x y : ℝ=>x+y) hfval hrval).trans (add_zero _))
end Horizontal
section Transport
variable {E F H H' X Y : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace H] [TopologicalSpace H'] [TopologicalSpace X] [TopologicalSpace Y]
  [ChartedSpace H X] [ChartedSpace H' Y]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F H'}
  [IsManifold I ∞ X] [IsManifold J ∞ Y]

omit [IsManifold I ∞ X] [IsManifold J ∞ Y] in
private theorem pullback_rate (e : PartialDiffeomorph I J X Y ∞)
    (f : Y→ℝ) (hf : ContMDiff J 𝓘(ℝ,ℝ) ∞ f)
    (V : (y:Y)→TangentSpace J y) (x:X) (hx:x∈e.source) :
    NormedSpace.fromTangentSpace (f (e x))
      (mfderiv I 𝓘(ℝ,ℝ) (f ∘ e) x (_root_.VectorField.mpullback I J e V x)) =
    NormedSpace.fromTangentSpace (f (e x)) (mfderiv J 𝓘(ℝ,ℝ) f (e x) (V (e x))) := by
  have he := (DifferentialGeometry.VectorField.isInvertible_mfderiv_partialDiffeomorph
    e (by simp) hx).self_apply_inverse (V (e x))
  have hc := congrArg (fun A : TangentSpace I x →L[ℝ] ℝ =>
    A (_root_.VectorField.mpullback I J e V x))
    (mfderiv_comp x (hf.mdifferentiableAt (by simp)) (e.mdifferentiableAt (by simp) hx))
  exact hc.trans (congrArg (fun v=> (mfderiv J 𝓘(ℝ,ℝ) f (e x) v : ℝ)) he)

omit [IsManifold I ∞ X] in
private theorem rate_congr {f g : X→ℝ} {x:X} (h : f =ᶠ[𝓝 x] g)
    (v : TangentSpace I x) :
    NormedSpace.fromTangentSpace (f x) (mfderiv I 𝓘(ℝ,ℝ) f x v) =
    NormedSpace.fromTangentSpace (g x) (mfderiv I 𝓘(ℝ,ℝ) g x v) := by
  have hd : (mfderiv I 𝓘(ℝ,ℝ) f x : TangentSpace I x →L[ℝ] ℝ) =
      mfderiv I 𝓘(ℝ,ℝ) g x := h.mfderiv_eq
  exact congrArg (fun A : TangentSpace I x →L[ℝ] ℝ=>A v) hd
end Transport

section EndLocal
variable {P : Type*} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold (𝓘(ℝ,Euclidean4)) ∞ P]
  {E H X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace X] [ChartedSpace H X]
  {J : ModelWithCorners ℝ E H} [IsManifold J ∞ X]

/-- A genuine native horizontal unit-speed field transported through a real
product chart. The end unit-speed field is constructed from noncriticality. -/
theorem exists_local_horizontal_transport
    (e : PartialDiffeomorph ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) J (P×unitInterval) X ∞)
    (g height : X→ℝ) (f : P→ℝ)
    (hf : ContMDiff (𝓘(ℝ,Euclidean4)) 𝓘(ℝ,ℝ) ∞ f)
    (r : unitInterval→ℝ) (hr : ContMDiff (𝓡∂ 1) 𝓘(ℝ,ℝ) ∞ r)
    (N : Set X) (hN : IsOpen N)
    (hform : ∀q∈e.source,e q∈N→g (e q)=f q.1+r q.2)
    (hheight : ∀q∈e.source,height (e q)=(q.2:ℝ))
    (x:X) (hx:x∈e.target) (hxN:x∈N)
    (hreg : ¬IsCriticalPointAt (𝓘(ℝ,Euclidean4)) f (e.symm x).1) :
    ∃ O : Set X,x∈O ∧ IsOpen O ∧ O⊆N ∩ e.target ∧
      ∃ V : (y:X)→TangentSpace J y,
        ContMDiffOn J J.tangent ∞ (fun y=>(⟨y,V y⟩ : TangentBundle J X)) O ∧
        (∀y∈O,NormedSpace.fromTangentSpace (g y) (mfderiv J 𝓘(ℝ,ℝ) g y (V y))=-1) ∧
        (∀y∈O,NormedSpace.fromTangentSpace (height y)
          (mfderiv J 𝓘(ℝ,ℝ) height y (V y))=0) := by
  obtain ⟨L,hxL,hL,V,hVrate,hVsmooth⟩ :=
    exists_open_unitSpeedVectorField_at_noncritical (𝓘(ℝ,Euclidean4)) f hf hreg
  let O := (e.target ∩ e.symm ⁻¹' (L ×ˢ (univ:Set unitInterval))) ∩ N
  have hO : IsOpen O :=
    ((e.symm.contMDiffOn.continuousOn).isOpen_inter_preimage e.open_target
      (hL.prod isOpen_univ)).inter hN
  let W := _root_.VectorField.mpullback J ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) e.symm
    (horizontalLift V)
  refine ⟨O,⟨⟨hx,hxL,mem_univ _⟩,hxN⟩,hO,fun y hy=>⟨hy.2,hy.1.1⟩,W,?_,?_,?_⟩
  · intro y hy
    exact (DifferentialGeometry.VectorField.contMDiffAt_mpullback_partialDiffeomorph
      e.symm (by simp) hy.1.1
      (horizontalLift_smoothAt V (e.symm y)
        (hVsmooth.contMDiffAt (hL.mem_nhds hy.1.2.1)))).contMDiffWithinAt
  · intro y hy
    have heq : g =ᶠ[𝓝 y] (fun q:P×unitInterval=>f q.1+r q.2) ∘ e.symm := by
      filter_upwards [hO.mem_nhds hy] with z hz
      have hi : e (e.symm z)=z := e.right_inv hz.1.1
      have hh := hform (e.symm z) (e.map_target hz.1.1) (hi.symm ▸ hz.2)
      exact (congrArg g hi.symm).trans hh
    exact (rate_congr heq (W y)).trans
      ((pullback_rate e.symm (fun q:P×unitInterval=>f q.1+r q.2)
        ((hf.comp contMDiff_fst).add (hr.comp contMDiff_snd))
        (horizontalLift V) y hy.1.1).trans
          ((horizontalLift_value f hf V r hr (e.symm y)).trans (hVrate _ hy.1.2.1)))
  · intro y hy
    have heq : height =ᶠ[𝓝 y] (fun q:P×unitInterval=>(q.2:ℝ)) ∘ e.symm := by
      filter_upwards [e.open_target.mem_nhds hy.1.1] with z hz
      have hi : e (e.symm z)=z := e.right_inv hz
      exact (congrArg height hi.symm).trans (hheight (e.symm z) (e.map_target hz))
    have hvalue := horizontalLift_value (fun _ : P=>(0:ℝ)) contMDiff_const V
      (fun t : unitInterval=>(t:ℝ)) contMDiff_subtypeVal_Icc (e.symm y)
    have hz : NormedSpace.fromTangentSpace ((e.symm y).2:ℝ)
        (mfderiv ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) 𝓘(ℝ,ℝ)
          (fun q:P×unitInterval=>(q.2:ℝ)) (e.symm y) (horizontalLift V (e.symm y)))=0 := by
      exact (rate_congr (Filter.Eventually.of_forall (fun q : P×unitInterval =>
        (zero_add (q.2:ℝ)).symm)) (horizontalLift V (e.symm y))).trans
          (hvalue.trans (by
            change (mfderiv (𝓘(ℝ,Euclidean4)) 𝓘(ℝ,ℝ) (fun _ : P=>(0:ℝ))
              (e.symm y).1 (V (e.symm y).1) : ℝ)=0
            have hc : (mfderiv (𝓘(ℝ,Euclidean4)) 𝓘(ℝ,ℝ) (fun _ : P=>(0:ℝ))
              (e.symm y).1 : TangentSpace (𝓘(ℝ,Euclidean4)) (e.symm y).1 →L[ℝ] ℝ)=0 := by
              exact mfderiv_const
            exact congrArg (fun A : TangentSpace (𝓘(ℝ,Euclidean4)) (e.symm y).1 →L[ℝ] ℝ =>
              A (V (e.symm y).1)) hc))
    exact (rate_congr heq (W y)).trans
      ((pullback_rate e.symm (fun q:P×unitInterval=>(q.2:ℝ))
        (contMDiff_subtypeVal_Icc.comp contMDiff_snd) (horizontalLift V) y hy.1.1).trans hz)
end EndLocal
end Poincare4D.RegularSlabFields
