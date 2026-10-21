import SmoothSignedBoundaryTarget

noncomputable section
set_option autoImplicit false
open Set Function Topology
open scoped Manifold ContDiff unitInterval
namespace Poincare4D.SmoothSignedWhitneyBoundaries
open CleanSphereArcs SmoothDisjointSphereArcs TransverseSphereIntersections
universe u v w
local instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3))=2+1) := ⟨by simp⟩
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type v} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
    {V : Type w} [TopologicalSpace V] [ChartedSpace H V]

theorem equalTangentFiber_comp {x y z : V} (hxy : x=y) (hyz : y=z)
    (v : TangentSpace J x) :
    equalTangentFiber J hyz (equalTangentFiber J hxy v)=
      equalTangentFiber J (hxy.trans hyz) v := by
  subst y
  subst z
  rfl

/-- Chain-rule membership in the actual sheet derivative ranges, followed by
Mathlib's EXISTING two-vector criterion. DS100's fixed CellBoundary3 source
cannot be silently identified with the supplied metric SphereTwo. -/
theorem transverse_lifted_corner
    (f g : C(SphereTwo,V)) (hfs : ContMDiff (𝓡 2) J ∞ f)
    (hgs : ContMDiff (𝓡 2) J ∞ g)
    (Γ Δ : ℝ → SphereTwo) (hΓ : ContMDiff 𝓘(ℝ,ℝ) (𝓡 2) ∞ Γ)
    (hΔ : ContMDiff 𝓘(ℝ,ℝ) (𝓡 2) ∞ Δ)
    (t : ℝ) (x : V) (hL : f (Γ t)=x) (hR : g (Δ t)=x)
    (ht : SphereMeetTransverseAt J f g (Γ t) (Δ t) (hL.trans hR.symm))
    (hvL : mfderiv 𝓘(ℝ,ℝ) J (f ∘ Γ) t (1:ℝ)≠0)
    (hvR : mfderiv 𝓘(ℝ,ℝ) J (g ∘ Δ) t (1:ℝ)≠0) :
    CornerVelocitiesAt J (f ∘ Γ) (g ∘ Δ) x t := by
  let h : f (Γ t)=g (Δ t) := hL.trans hR.symm
  let A := mfderiv (𝓡 2) J f (Γ t)
  let B := (equalTangentFiber J h.symm).toContinuousLinearMap.comp
    (mfderiv (𝓡 2) J g (Δ t))
  let vL := mfderiv 𝓘(ℝ,ℝ) J (f ∘ Γ) t (1:ℝ)
  let vR := equalTangentFiber J h.symm (mfderiv 𝓘(ℝ,ℝ) J (g ∘ Δ) t (1:ℝ))
  have hc : IsCompl A.range B.range := ht
  have hmemL : vL∈A.range := by
    refine ⟨mfderiv 𝓘(ℝ,ℝ) (𝓡 2) Γ t (1:ℝ),?_⟩
    exact (mfderiv_comp_apply t (hfs.mdifferentiableAt (by simp))
      (hΓ.mdifferentiableAt (by simp)) (1:ℝ)).symm
  have hmemR : vR∈B.range := by
    refine ⟨mfderiv 𝓘(ℝ,ℝ) (𝓡 2) Δ t (1:ℝ),?_⟩
    exact congrArg (equalTangentFiber J h.symm)
      (mfderiv_comp_apply t (hgs.mdifferentiableAt (by simp))
        (hΔ.mdifferentiableAt (by simp)) (1:ℝ)).symm
  have hvR' : vR≠0 := by
    intro hz
    apply hvR
    apply (equalTangentFiber J h.symm).injective
    simpa [vR] using hz
  have hli : LinearIndependent ℝ ![vL,vR] := by
    apply (LinearIndependent.pair_iff' hvL).mpr
    intro c he
    exact hvR' (Submodule.disjoint_def.mp hc.disjoint _
      (he ▸ A.range.smul_mem c hmemL) hmemR)
  let eL := equalTangentFiber J hL
  let eR := equalTangentFiber J hR
  refine ⟨hL,hR,?_,?_,?_⟩
  · intro hz
    apply hvL
    apply eL.injective
    simpa using hz
  · intro hz
    apply hvR
    apply eR.injective
    simpa using hz
  · have hm := hli.map' eL.toLinearMap (LinearMap.ker_eq_bot.mpr eL.injective)
    have hvec : eL.toLinearMap ∘ (![vL,vR] : Fin 2 → TangentSpace J (f (Γ t)))=
        ![eL vL,eR (mfderiv 𝓘(ℝ,ℝ) J (g ∘ Δ) t (1:ℝ))] := by
      funext i
      fin_cases i
      · rfl
      · exact equalTangentFiber_comp h.symm hL _
    rw [hvec] at hm
    exact hm

/-- The velocities belong to the very extensions retained in the selected
pair. Regularity gives nonzero evaluation at 1; no new curves are selected. -/
theorem selected_pair_corner (f g : C(SphereTwo,V))
    (hfs : ContMDiff (𝓡 2) J ∞ f) (hgs : ContMDiff (𝓡 2) J ∞ g)
    (htrans : ∀ a b (h : f a=g b), SphereMeetTransverseAt J f g a b h)
    (A : LiftedSmoothPair J f g) (t : ℝ) (ht : t∈Icc (0:ℝ) 1) (x : V)
    (hL : A.smooth.leftExtension t=x) (hR : A.smooth.rightExtension t=x) :
    CornerVelocitiesAt J A.smooth.leftExtension A.smooth.rightExtension x t := by
  have hone : (1 : TangentSpace 𝓘(ℝ,ℝ) t)≠0 := by change (1:ℝ)≠0; norm_num
  have hvL : mfderiv 𝓘(ℝ,ℝ) J A.smooth.leftExtension t (1:ℝ)≠0 := by
    intro hz
    apply hone
    apply A.smooth.left_regular t ht
    rw [map_zero]
    convert! hz using 1
  have hvR : mfderiv 𝓘(ℝ,ℝ) J A.smooth.rightExtension t (1:ℝ)≠0 := by
    intro hz
    apply hone
    apply A.smooth.right_regular t ht
    rw [map_zero]
    convert! hz using 1
  rw [A.left_factor] at hL
  rw [A.right_factor] at hR
  rw [A.left_factor,A.right_factor]
  apply transverse_lifted_corner f g hfs hgs A.leftSource A.rightSource
    A.left_source_smooth A.right_source_smooth t x hL hR
    (htrans _ _ (hL.trans hR.symm))
  · rw [A.left_factor] at hvL
    exact hvL
  · rw [A.right_factor] at hvR
    exact hvR

end Poincare4D.SmoothSignedWhitneyBoundaries
