import RegularSlabFields

/-! Horizontal seeds for arbitrary smooth functions near an actual product end.
Unlike the old slab transport theorem, no collar formula for g is assumed.
The short lift-smoothness and rate-congruence proofs below reproduce the
corresponding private lemmas of RegularSlabFields with explicit provenance.
The pointwise arbitrary-g rate uses public inverse_mfderiv and face chain rule. -/

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace Manifold
open scoped Manifold ContDiff Classical

namespace Poincare4D.NativeEndHorizontalSeed

open DifferentialGeometry.Topology.Morse RegularSlabFields

variable {P : Type*} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold (𝓘(ℝ,Euclidean4)) ∞ P]

/-- Same proof as the private RegularSlabFields.horizontalLift_smoothAt. -/
theorem horizontalLift_smoothAt
    (V : (x:P) → TangentSpace 𝓘(ℝ,Euclidean4) x) (q : P×unitInterval)
    (hV : ContMDiffAt 𝓘(ℝ,Euclidean4) (𝓘(ℝ,Euclidean4)).tangent ∞
      (fun x => (⟨x,V x⟩ : TangentBundle 𝓘(ℝ,Euclidean4) P)) q.1) :
    ContMDiffAt ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1))
      (((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)).tangent) ∞
      (fun q => (⟨q,horizontalLift V q⟩ :
        TangentBundle ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) (P×unitInterval))) q := by
  exact (contMDiff_equivTangentBundleProd_symm (I:=𝓘(ℝ,Euclidean4)) (I':=𝓡∂ 1)
    (n:=∞)).contMDiffAt.comp q
      ((hV.comp q contMDiffAt_fst).prodMk
        ((Bundle.contMDiff_zeroSection (IB:=𝓡∂ 1) ℝ (TangentSpace (𝓡∂ 1))).contMDiffAt.comp q contMDiffAt_snd))

omit [IsManifold (𝓘(ℝ,Euclidean4)) ∞ P] in
theorem horizontalLift_height_rate
    (V : (x:P) → TangentSpace 𝓘(ℝ,Euclidean4) x) (q : P×unitInterval) :
    (mfderiv ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) 𝓘(ℝ,ℝ)
      (fun y : P×unitInterval => (y.2 : ℝ)) q (horizontalLift V q) : ℝ) = 0 := by
  have hr : ContMDiff (𝓡∂ 1) 𝓘(ℝ,ℝ) ∞
      (fun t : unitInterval => (t : ℝ)) := contMDiff_subtypeVal_Icc
  have hc := congrArg
    (fun A : TangentSpace ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) q →L[ℝ] ℝ =>
      A (horizontalLift V q))
    (mfderiv_comp q (hr.mdifferentiableAt (by simp))
      (mdifferentiableAt_snd (I:=𝓘(ℝ,Euclidean4)) (I':=𝓡∂ 1)))
  calc
    _ = (mfderiv (𝓡∂ 1) 𝓘(ℝ,ℝ) (fun t : unitInterval => (t : ℝ)) q.2 0 : ℝ) := by
      convert! hc using 1
      simp only [mfderiv_snd]
      rfl
    _ = 0 := map_zero _

section Transport

variable {E H X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace X] [ChartedSpace H X]
  {J : ModelWithCorners ℝ E H} [IsManifold J ∞ X]

omit [IsManifold (𝓘(ℝ,Euclidean4)) ∞ P] [IsManifold J ∞ X] in
/-- Same short proof as private RegularSlabFields.pullback_rate, specialized
to the product source actually needed for the height coordinate. -/
theorem pullback_rate
    (e : PartialDiffeomorph J ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) X (P×unitInterval) ∞)
    (f : P×unitInterval → ℝ)
    (hf : ContMDiff ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) 𝓘(ℝ,ℝ) ∞ f)
    (V : (q:P×unitInterval) → TangentSpace ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) q)
    (x:X) (hx:x∈e.source) :
    (mfderiv J 𝓘(ℝ,ℝ) (f ∘ e) x
      (_root_.VectorField.mpullback J ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) e V x) : ℝ) =
      (mfderiv ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) 𝓘(ℝ,ℝ) f (e x) (V (e x)) : ℝ) := by
  have he := (DifferentialGeometry.VectorField.isInvertible_mfderiv_partialDiffeomorph
    e (by simp) hx).self_apply_inverse (V (e x))
  have hc := congrArg (fun A : TangentSpace J x →L[ℝ] ℝ =>
    A (_root_.VectorField.mpullback J ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) e V x))
    (mfderiv_comp x (hf.mdifferentiableAt (by simp)) (e.mdifferentiableAt (by simp) hx))
  exact hc.trans (congrArg (fun v =>
    (mfderiv ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) 𝓘(ℝ,ℝ) f (e x) v : ℝ)) he)

omit [IsManifold (𝓘(ℝ,Euclidean4)) ∞ P] [IsManifold J ∞ X] in
/-- Pointwise chain rule for arbitrary g at the original fixed end. This
does not require g to have any product/constant-shift collar form. -/
theorem pullback_horizontal_face_rate
    (e : PartialDiffeomorph ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) J (P×unitInterval) X ∞)
    (g : X → ℝ) (hg : ContMDiff J 𝓘(ℝ,ℝ) ∞ g)
    (t₀ : unitInterval) (hface : ∀ p : P, (p,t₀)∈e.source)
    (V : (x:P) → TangentSpace 𝓘(ℝ,Euclidean4) x) (p:P) :
    (mfderiv J 𝓘(ℝ,ℝ) g (e (p,t₀))
      (_root_.VectorField.mpullback J ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1))
        e.symm (horizontalLift V) (e (p,t₀))) : ℝ) =
      (mfderiv 𝓘(ℝ,Euclidean4) 𝓘(ℝ,ℝ) (fun x => g (e (x,t₀))) p (V p) : ℝ) := by
  have hm : MDifferentiableAt ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) 𝓘(ℝ,ℝ)
      (g ∘ e) (p,t₀) :=
    (hg.mdifferentiableAt (by simp)).comp (p,t₀) (e.mdifferentiableAt (by simp) (hface p))
  have hprod := congrArg
    (fun A : TangentSpace ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) (p,t₀) →L[ℝ] ℝ =>
      A (horizontalLift V (p,t₀)))
    (mfderiv_comp (p,t₀) (hg.mdifferentiableAt (by simp))
      (e.mdifferentiableAt (by simp) (hface p)))
  have hslice : (mfderiv 𝓘(ℝ,Euclidean4) 𝓘(ℝ,ℝ)
      (fun x => g (e (x,t₀))) p (V p) : ℝ) =
      (mfderiv ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) 𝓘(ℝ,ℝ)
        (g ∘ e) (p,t₀) (horizontalLift V (p,t₀)) : ℝ) := by
    have hh := congrArg (fun A : TangentSpace 𝓘(ℝ,Euclidean4) p →L[ℝ] ℝ => A (V p))
      (mfderiv_comp p hm (mdifferentiableAt_id.prodMk mdifferentiableAt_const))
    convert! hh using 1
    simp only [id_eq, mfderiv_prod_left]
    rfl
  change (mfderiv J 𝓘(ℝ,ℝ) g (e (p,t₀)))
    ((mfderiv J ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) e.symm (e (p,t₀))).inverse
      (horizontalLift V (e.symm (e (p,t₀))))) = _
  rw [DifferentialGeometry.VectorField.inverse_mfderiv_partialDiffeomorph
    e.symm (by simp) (e.map_source (hface p))]
  erw [e.left_inv (hface p)]
  exact hprod.symm.trans hslice.symm

/-- Produce a genuine open spatial seed: at the end point its arbitrary-g
rate equals -1, while its ORIGINAL height rate vanishes on the whole open
neighborhood. Only the endpoint restriction needs be noncritical. -/
theorem exists_product_end_horizontal_seed
    (e : PartialDiffeomorph ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) J (P×unitInterval) X ∞)
    (g height : X → ℝ) (hg : ContMDiff J 𝓘(ℝ,ℝ) ∞ g)
    (t₀ : unitInterval) (hface : ∀ p : P, (p,t₀)∈e.source)
    (hheight : ∀ q∈e.source, height (e q) = (q.2 : ℝ))
    (p:P) (hreg : ¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) (fun x => g (e (x,t₀))) p) :
    ∃ O : Set X, e (p,t₀)∈O ∧ IsOpen O ∧ O⊆e.target ∧
      ∃ V : (x:X) → TangentSpace J x,
        ContMDiffOn J J.tangent ∞ (fun x => (⟨x,V x⟩ : TangentBundle J X)) O ∧
        (mfderiv J 𝓘(ℝ,ℝ) g (e (p,t₀)) (V (e (p,t₀))) : ℝ) = -1 ∧
        ∀ x∈O, (mfderiv J 𝓘(ℝ,ℝ) height x (V x) : ℝ) = 0 := by
  have hef : ContMDiff 𝓘(ℝ,Euclidean4) J ∞ (fun x:P => e (x,t₀)) := by
    intro x
    exact (e.contMDiffOn.contMDiffAt (e.open_source.mem_nhds (hface x))).comp x
      (contMDiffAt_id.prodMk contMDiffAt_const)
  obtain ⟨L,hpL,hL,V,hVrate,hVsmooth⟩ :=
    exists_open_unitSpeedVectorField_at_noncritical 𝓘(ℝ,Euclidean4)
      (fun x => g (e (x,t₀))) (hg.comp hef) hreg
  let O := e.target ∩ e.symm ⁻¹' (L ×ˢ (univ : Set unitInterval))
  have hO : IsOpen O :=
    (e.symm.contMDiffOn.continuousOn).isOpen_inter_preimage e.open_target (hL.prod isOpen_univ)
  let W := _root_.VectorField.mpullback J ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1))
    e.symm (horizontalLift V)
  have hpO : e (p,t₀) ∈ O := by
    refine ⟨e.map_source (hface p),?_⟩
    change e.symm (e (p,t₀)) ∈ L ×ˢ (univ : Set unitInterval)
    erw [e.left_inv (hface p)]
    exact ⟨hpL,mem_univ _⟩
  refine ⟨O,hpO,hO,fun _ hx=>hx.1,W,?_,?_,?_⟩
  · intro x hx
    exact (DifferentialGeometry.VectorField.contMDiffAt_mpullback_partialDiffeomorph
      e.symm (by simp) hx.1
      (horizontalLift_smoothAt V (e.symm x)
        (hVsmooth.contMDiffAt (hL.mem_nhds hx.2.1)))).contMDiffWithinAt
  · exact (pullback_horizontal_face_rate e g hg t₀ hface V p).trans (hVrate p hpL)
  · intro x hx
    have heq : height =ᶠ[𝓝 x] (fun q:P×unitInterval => (q.2 : ℝ)) ∘ e.symm := by
      filter_upwards [e.open_target.mem_nhds hx.1] with y hy
      have hi : e (e.symm y) = y := e.right_inv hy
      exact (congrArg height hi.symm).trans (hheight (e.symm y) (e.map_target hy))
    have hd : (mfderiv J 𝓘(ℝ,ℝ) height x : TangentSpace J x →L[ℝ] ℝ) =
        mfderiv J 𝓘(ℝ,ℝ) ((fun q:P×unitInterval => (q.2 : ℝ)) ∘ e.symm) x :=
      heq.mfderiv_eq
    have hc := congrArg (fun A : TangentSpace J x →L[ℝ] ℝ => A (W x)) hd
    exact hc.trans ((pullback_rate e.symm (fun q:P×unitInterval => (q.2 : ℝ))
      (contMDiff_subtypeVal_Icc.comp contMDiff_snd) (horizontalLift V) x hx.1).trans
        (horizontalLift_height_rate V (e.symm x)))

end Transport
end Poincare4D.NativeEndHorizontalSeed

#print axioms Poincare4D.NativeEndHorizontalSeed.exists_product_end_horizontal_seed
