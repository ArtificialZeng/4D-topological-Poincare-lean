import RelativeNormalTarget

noncomputable section
set_option autoImplicit false
open Set Function Filter Metric Bundle Topology
open scoped Manifold ContDiff Classical
namespace Poincare4D.RelativeNormalSupported
open ManifoldRelativeImmersion ActualImmersionNormalFrame ActualNormalQuotientBundle
open ActualSmoothNormalFrameApproximation
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]

/-- The inverse actual native/pullback smoothness bridge, locally on O.
No global tangent-space triviality is assumed. -/
theorem pullback_smoothOn_of_native
    (d : ℂ→X) (hd : ContMDiff IPlane JFour ∞ d)
    (a : ∀z:ℂ,TangentSpace JFour (d z)) (O : Set ℂ) (hO : IsOpen O)
    (ha : ContMDiffOn IPlane (JFour.prod 𝓘(ℝ,EuclideanSpace ℝ (Fin 4))) ∞
      (fun z=>(⟨d z,a z⟩ : TangentBundle JFour X)) O) :
    ContMDiffOn IPlane (IPlane.prod 𝓘(ℝ,EuclideanSpace ℝ (Fin 4))) ∞
      (fun z=>(⟨z,a z⟩ : TotalSpace (EuclideanSpace ℝ (Fin 4)) (diskTangent d hd))) O := by
  intro z hz
  let e := trivializationAt (EuclideanSpace ℝ (Fin 4)) (TangentSpace JFour) (d z)
  let ep := trivializationAt (EuclideanSpace ℝ (Fin 4)) (diskTangent d hd) z
  have he : d z∈e.baseSet := mem_baseSet_trivializationAt _ _ _
  have hep : z∈ep.baseSet := mem_baseSet_trivializationAt _ _ _
  have hcoords := ((e.contMDiffAt_iff (e.mem_source.mpr he)).mp
    (ha.contMDiffAt (hO.mem_nhds hz))).2
  exact ((ep.contMDiffAt_section_iff hep).mpr hcoords).contMDiffWithinAt

/-- True supported-product smoothness: a is smooth only on O. -/
theorem smooth_supported_blend
    (d : ℂ→X) (hd : ContMDiff IPlane JFour ∞ d)
    (a : ∀z:ℂ,TangentSpace JFour (d z)) (O : Set ℂ) (hO : IsOpen O)
    (ha : ContMDiffOn IPlane (JFour.prod 𝓘(ℝ,EuclideanSpace ℝ (Fin 4))) ∞
      (fun z=>(⟨d z,a z⟩ : TangentBundle JFour X)) O)
    (p : ℂ→ℝ) (hp : ContMDiff IPlane 𝓘(ℝ,ℝ) ∞ p) (hps : tsupport p⊆O)
    (s : Cₛ^∞⟮IPlane; EuclideanSpace ℝ (Fin 4), diskTangent d hd⟯) :
    ContMDiff IPlane (JFour.prod 𝓘(ℝ,EuclideanSpace ℝ (Fin 4))) ∞
      (fun z=>(⟨d z,p z • a z+(1-p z) • (show TangentSpace JFour (d z) from s z)⟩ : TangentBundle JFour X)) := by
  letI : ∀z,AddCommGroup (diskTangent d hd z) :=
    fun z=>inferInstanceAs (AddCommGroup (TangentSpace JFour (d z)))
  have hA := pullback_smoothOn_of_native d hd a O hO ha
  have hpa := hp.contMDiffOn.smul_section_of_tsupport (I:=IPlane)
    (F:=EuclideanSpace ℝ (Fin 4)) (V:=diskTangent d hd) hO hps hA
  have hrest := ((contMDiff_const (c:=(1:ℝ))).sub hp).smul_section (I:=IPlane)
    (F:=EuclideanSpace ℝ (Fin 4)) (V:=diskTangent d hd) s.contMDiff
  let v : Cₛ^∞⟮IPlane; EuclideanSpace ℝ (Fin 4), diskTangent d hd⟯ :=
    ⟨fun z=>p z • (show diskTangent d hd z from a z)+(1-p z) • s z,hpa.add_section hrest⟩
  exact native_smooth_of_pullback_section d hd v

#print axioms pullback_smoothOn_of_native
#print axioms smooth_supported_blend
end Poincare4D.RelativeNormalSupported
