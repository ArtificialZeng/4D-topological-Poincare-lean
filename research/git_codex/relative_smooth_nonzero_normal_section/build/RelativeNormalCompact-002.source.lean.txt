import RelativeNormalApproximation
import RelativeNormalSupported

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option linter.style.haveILetI false
open Set Function Filter Metric Bundle Topology
open scoped Manifold ContDiff Classical
namespace Poincare4D.RelativeNormalCompact
open ManifoldRelativeImmersion ActualImmersionNormalFrame ActualNormalQuotientBundle
open ActualSmoothNormalFrameApproximation ActualGlobalNormalFrame
open RelativeNormalTargets RelativeNormalApproximation RelativeNormalSupported
open NativeRelativeCriticalSwap.NativeLocalRateCutoff

/-- Actual variable-coordinate approximation of an arbitrary supplied
continuous nonzero sigma, followed by the genuine relative supported patch. -/
theorem relativeSmoothNonzeroOnCompactTarget_holds : relativeSmoothNonzeroOnCompactTarget := by
  intro X _ _ _ _ d hd S hS _ himm hint sigma hsigma hnonzero a O hO ha hagrees K hK hKS
  obtain ⟨B,e,he,hlin,_b,_hcoord,_hcont,_hcharts,_v₀,_hv₀,_hq₀⟩ :=
    globalNativeNormalFrameTarget_holds X d hd S hS himm hint
  letI : ∀z,AddCommGroup (diskTangent d hd z) :=
    fun z=>inferInstanceAs (AddCommGroup (TangentSpace JFour (d z)))
  letI := B.fiberBundle
  letI := B.vectorBundle
  letI := hlin
  have hbase : ∀z:S,z∈e.baseSet := by intro z;rw [he];trivial
  let E := fun z:S=>e.linearEquivAt ℝ z (hbase z)
  let L : ∀z:S,diskTangent d hd z→ₗ[ℝ]ℂ := fun z=>
    (E z).toLinearMap.comp (mfderiv IPlane JFour d z).range.mkQ
  have hL : ∀s : Cₛ^∞⟮IPlane; EuclideanSpace ℝ (Fin 4), diskTangent d hd⟯,
      Continuous (fun z:S=>L z (s z)) := by
    intro s
    have hv := native_restricted_section_continuous d S (fun z=>s z)
      (native_smooth_of_pullback_section d hd s).continuous
    have hq := B.quotient_continuous.comp hv
    exact (e.continuousOn.comp_continuous hq (fun z=>e.mem_source.mpr (hbase z))).snd
  have hsurj : ∀z:S,Surjective (L z) := fun z=>
    (E z).surjective.comp (mfderiv IPlane JFour d z).range.mkQ_surjective
  let center : S→ℂ := fun z=>(e ⟨z,sigma z⟩).2
  have hc : Continuous center :=
    (e.continuousOn.comp_continuous hsigma (fun z=>e.mem_source.mpr (hbase z))).snd
  have hcn : ∀z:S,center z≠0 := by
    intro z hz
    apply hnonzero z
    apply (E z).injective
    change center z=E z 0
    rw [hz,map_zero]
  let radius : S→ℝ := fun z=>‖center z‖/2
  have hr : Continuous radius := hc.norm.div_const 2
  have hrp : ∀z,0<radius z := fun z=>div_pos (norm_pos_iff.mpr (hcn z)) (by norm_num)
  obtain ⟨s,hs⟩ := exists_smooth_section_variable_coordinate_approx
    (F:=EuclideanSpace ℝ (Fin 4)) (diskTangent d hd) S hS.isClosed
    L hL hsurj center hc radius hr hrp
  obtain ⟨C,hC,hKC,hCO⟩ := exists_compact_between hK hO (hKS.trans inter_subset_right)
  obtain ⟨p,hp,hpb,hpone,_hpc,hps⟩ := exists_compact_cutoff IPlane C O hC hO hCO
  let v : ∀z:ℂ,TangentSpace JFour (d z) :=
    fun z=>p z • a z+(1-p z) • (show TangentSpace JFour (d z) from s z)
  have hv := smooth_supported_blend d hd a O hO ha p hp hps s
  have hball : ∀z:S,L z (v z)∈ball (center z) (radius z) := by
    intro z
    have heq : L z (v z)=p z • L z (a z)+(1-p z) • L z (s z) := by
      change L z (p z • (show diskTangent d hd z from a z)+(1-p z) • s z)=_
      rw [map_add,map_smul,map_smul]
    rw [heq]
    by_cases hz : p z=0
    · simpa only [hz,zero_smul,sub_zero,one_smul,zero_add,mem_ball] using hs z
    · have hzO : (z:ℂ)∈O := hps (subset_tsupport p hz)
      have hA : L z (a z)=center z := by
        dsimp [L]
        change E z (Submodule.Quotient.mk (a z))=center z
        rw [hagrees z hzO]
        rfl
      have haBall : L z (a z)∈ball (center z) (radius z) := by
        rw [hA]
        exact mem_ball_self (hrp z)
      have hsBall : L z (s z)∈ball (center z) (radius z) := hs z
      exact (convex_ball (center z) (radius z)) haBall hsBall
        (hpb z).1 (sub_nonneg.mpr (hpb z).2) (by ring : p z+(1-p z)=1)
  refine ⟨v,hv,?_,interior C,isOpen_interior,hKC,interior_subset.trans hCO,?_⟩
  · intro z hz hq
    let zz : S := ⟨z,hz⟩
    have hzero : L zz (v z)=0 := by
      change E zz (Submodule.Quotient.mk (v z))=0
      rw [hq,map_zero]
    have hh := hball zz
    rw [hzero,mem_ball,dist_zero_left] at hh
    dsimp [radius] at hh
    linarith [norm_nonneg (center zz)]
  · intro z hz
    change p z • a z+(1-p z) • (show TangentSpace JFour (d z) from s z)=a z
    rw [hpone z (interior_subset hz),sub_self,one_smul]
    change a z+(0:ℝ) • (show TangentSpace JFour (d z) from s z)=a z
    rw [zero_smul,add_zero]

#print axioms relativeSmoothNonzeroOnCompactTarget_holds
end Poincare4D.RelativeNormalCompact
