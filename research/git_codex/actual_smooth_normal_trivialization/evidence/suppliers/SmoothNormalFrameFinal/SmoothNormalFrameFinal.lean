import BundleFrameOpenness
import OpenRegularRoom

noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false
open Set Function Filter Metric Bundle Topology
open scoped Manifold ContDiff Classical

namespace Poincare4D.ActualSmoothNormalFrameApproximation
open ManifoldRelativeImmersion ActualImmersionNormalFrame ActualNormalQuotientBundle
open ActualSmoothNormalQuotientBundle

/-- Original raw compact contractible rank/interior data produce two actual
native C-infinity tangent sections with a literal quotient basis on a genuine
open neighbourhood. The regular room is supplied by the independent C3 producer;
quotient-frame openness is proved using its genuine canonical bundle topology. -/
theorem actualSmoothNormalFrameTarget_holds : actualSmoothNormalFrameTarget := by
  intro X _ _ _ _ d hd S hS _ himm hint
  obtain ⟨v,hv,hbasis⟩ := smooth_native_frame_on_compact d hd S hS himm hint
  obtain ⟨R⟩ := regularRoom_of_native_rank d hd S himm hint
  let U : Set ℂ := R.omega
  let B := normalBundleFromCharts hd U (roomCharts hd R)
  letI := B.fiberBundle
  letI := B.vectorBundle
  let q : Fin 2 → ∀ z : U, NormalFiber d U z :=
    fun i z => Submodule.Quotient.mk (v i z)
  have hq : ∀ i, Continuous (fun z : U => (⟨z,q i z⟩ : NormalTotal d U)) := by
    intro i
    exact B.quotient_continuous.comp
      (native_restricted_section_continuous d U (v i) (hv i).continuous)
  let good : Set U := {z | LinearIndependent ℝ (fun i => q i z)}
  have hgood : IsOpen good := isOpen_linearIndependent_sections (F := ℂ) q hq
  let Ω : Set ℂ := Subtype.val '' good
  have hΩ : IsOpen Ω := R.omega.isOpen.isOpenEmbedding_subtypeVal.isOpenMap _ hgood
  have hΩU : Ω ⊆ U := by
    rintro z ⟨y,hy,rfl⟩
    exact y.property
  refine ⟨Ω,hΩ,?_,?_,?_,v,fun i => (hv i).contMDiffOn,?_⟩
  · intro z hz
    obtain ⟨b,hb⟩ := hbasis z hz
    refine ⟨⟨z,R.contains hz⟩,?_,rfl⟩
    change LinearIndependent ℝ (fun i => Submodule.Quotient.mk (v i z))
    have heq : (fun i => (Submodule.Quotient.mk (v i z) : DiskNormalQuotient d z))=b :=
      funext (fun i => (hb i).symm)
    rw [heq]
    exact b.linearIndependent
  · intro z hz
    exact R.injective_derivative z (hΩU hz)
  · intro z hz
    exact R.native_interior z (hΩU hz)
  · rintro z ⟨zz,hzz,rfl⟩
    let e := trivializationAt ℂ (NormalFiber d U) zz
    have he : zz ∈ e.baseSet := mem_baseSet_trivializationAt _ _ _
    have hdim : Fintype.card (Fin 2)=Module.finrank ℝ (NormalFiber d U zz) := by
      rw [(e.linearEquivAt ℝ zz he).finrank_eq]
      simp
    let b := basisOfLinearIndependentOfCardEqFinrank hzz hdim
    refine ⟨b,?_⟩
    intro i
    exact congrFun (coe_basisOfLinearIndependentOfCardEqFinrank hzz hdim) i

end Poincare4D.ActualSmoothNormalFrameApproximation
