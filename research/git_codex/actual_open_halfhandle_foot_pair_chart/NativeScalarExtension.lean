import NativeTimeDerivative
import DifferentialGeometry.Analysis.Calculus.SmoothExtension.HalfSpaceExtension
import DifferentialGeometry.Topology.Manifold.LocalDiffeomorph.PartialDiffeomorph

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
open Set Function Filter Topology
open scoped Manifold ContDiff

namespace Poincare4D.ActualOpenHalfhandleFootPairChart
open NativeArcNormalLift ManifoldArcRealization ActualWholeHalfhandleAmbientFeet

abbrev AmbientParameters := ArcParameters × ℝ
abbrev ambientModel := 𝓘(ℝ,AmbientParameters)

def nativeEmbed (z : ArcEndParameters) : AmbientParameters := (z.1,(z.2:ℝ))
def nativeClamp (z : AmbientParameters) : ArcEndParameters :=
  (z.1, projIcc 0 1 (by norm_num) z.2)

@[simp] theorem nativeClamp_embed (z : ArcEndParameters) : nativeClamp (nativeEmbed z)=z := by
  change (z.1, projIcc 0 1 (by norm_num) (z.2:ℝ)) = z
  apply Prod.ext
  · rfl
  · exact projIcc_of_mem (by norm_num) z.2.property

theorem nativeEmbed_smooth : ContMDiff arcEndModel ambientModel ∞ nativeEmbed :=
  (contMDiff_fst.fst.prodMk_space contMDiff_fst.snd).prodMk_space
    (contMDiff_subtypeVal_Icc.comp contMDiff_snd)

theorem nativeClamp_continuous : Continuous nativeClamp := by
  unfold nativeClamp
  fun_prop

theorem nativeClamp_smoothOn : ContMDiffOn ambientModel arcEndModel ∞ nativeClamp
    {z : AmbientParameters | z.2 ∈ Icc (0:ℝ) 1} := by
  have ht : ContMDiffOn ambientModel 𝓘(ℝ,ℝ) ∞
      (fun z : AmbientParameters => z.1.1) {z | z.2 ∈ Icc (0:ℝ) 1} :=
    contDiff_fst.fst.contMDiff.contMDiffOn
  have hv : ContMDiffOn ambientModel 𝓘(ℝ,Fin 3 → ℝ) ∞
      (fun z : AmbientParameters => z.1.2) {z | z.2 ∈ Icc (0:ℝ) 1} :=
    contDiff_fst.snd.contMDiff.contMDiffOn
  exact (ht.prodMk hv).prodMk
    (contMDiffOn_projIcc.comp contDiff_snd.contMDiff.contMDiffOn (fun _ hz => hz))

/-- The clamp is used only as a real ambient extension device. On the true
native strip it is exactly the identity in native labels. -/
theorem scalarClamp_smoothOn {O : Set ArcEndParameters}
    {f : ArcEndParameters → ℝ}
    (hf : ContMDiffOn arcEndModel 𝓘(ℝ,ℝ) ∞ f O) :
    ContDiffOn ℝ ∞ (f ∘ nativeClamp)
      (nativeClamp ⁻¹' O ∩ {z : AmbientParameters | z.2 ∈ Icc (0:ℝ) 1}) := by
  exact (hf.comp (nativeClamp_smoothOn.mono inter_subset_right)
    (fun _ hz => hz.1)).contDiffOn

/-- At a native lower-boundary point, only the scalar coordinate is extended.
The subsequent triangular map can therefore keep every other coordinate literal. -/
theorem exists_scalar_extension_at_zero
    {O : Set ArcEndParameters} (hO : IsOpen O)
    {f : ArcEndParameters → ℝ}
    (hf : ContMDiffOn arcEndModel 𝓘(ℝ,ℝ) ∞ f O)
    (p : ArcParameters) (hp : (p,(0:unitInterval)) ∈ O) :
    ∃ V : Set AmbientParameters, IsOpen V ∧ (p,0)∈V ∧
      V ⊆ nativeClamp ⁻¹' O ∧
      ∃ F : AmbientParameters → ℝ, ContDiffOn ℝ ∞ F V ∧
        ∀ z ∈ V, 0 ≤ z.2 → F z = f (nativeClamp z) := by
  let U : Set AmbientParameters := nativeClamp ⁻¹' O ∩ {z | z.2 < 1}
  have hU : IsOpen U := (hO.preimage nativeClamp_continuous).inter
    (isOpen_lt continuous_snd continuous_const)
  have hpU : (p,0)∈U := by
    refine ⟨?_, by norm_num⟩
    simpa [nativeClamp] using hp
  have hfs : ContDiffOn ℝ ∞ (f ∘ nativeClamp) (U ∩ (univ ×ˢ Ici (0:ℝ))) := by
    apply scalarClamp_smoothOn hf |>.mono
    intro z hz
    exact ⟨hz.1.1, hz.2.2, hz.1.2.le⟩
  obtain ⟨V,hV,hpV,hVU,F,hF,hEq⟩ :=
    DifferentialGeometry.Analysis.exists_contDiffOn_extension_across_halfSpace_boundary hU hpU hfs
  refine ⟨V,hV,hpV,fun z hz => (hVU hz).1,F,hF,?_⟩
  intro z hz hz0
  exact hEq ⟨hz,mem_univ _,hz0⟩

/-- Every old foot clock is strictly below the other native boundary. This
local extension applies both at clock zero and at every interior roof label. -/
theorem exists_scalar_extension
    {O : Set ArcEndParameters} (hO : IsOpen O)
    {f : ArcEndParameters → ℝ}
    (hf : ContMDiffOn arcEndModel 𝓘(ℝ,ℝ) ∞ f O)
    (z : ArcEndParameters) (hz : z ∈ O) (hz1 : (z.2:ℝ) < 1) :
    ∃ V : Set AmbientParameters, IsOpen V ∧ nativeEmbed z ∈ V ∧
      ∃ F : AmbientParameters → ℝ, ContDiffOn ℝ ∞ F V ∧
        ∀ w ∈ V, 0 ≤ w.2 → F w = f (nativeClamp w) := by
  by_cases hz0 : (z.2:ℝ) = 0
  · have hz0' : z.2 = (0:unitInterval) := Subtype.ext hz0
    have hp : (z.1,(0:unitInterval))∈O := by
      change ((z.1,z.2) : ArcEndParameters) ∈ O at hz
      rwa [hz0'] at hz
    obtain ⟨V,hV,hpV,_,F,hF,hEq⟩ := exists_scalar_extension_at_zero hO hf z.1 hp
    exact ⟨V,hV,by simpa [nativeEmbed,hz0] using hpV,F,hF,hEq⟩
  · let V : Set AmbientParameters := nativeClamp ⁻¹' O ∩ {w | w.2 ∈ Ioo (0:ℝ) 1}
    have hV : IsOpen V := (hO.preimage nativeClamp_continuous).inter
      (isOpen_Ioo.preimage continuous_snd)
    have hzV : nativeEmbed z ∈ V :=
      ⟨by simpa using hz, lt_of_le_of_ne z.2.property.1 (Ne.symm hz0), hz1⟩
    refine ⟨V,hV,hzV,f ∘ nativeClamp,?_,fun _ _ _ => rfl⟩
    exact (scalarClamp_smoothOn hf).mono (fun _ hw => ⟨hw.1,hw.2.1.le,hw.2.2.le⟩)

/-- The extension has the actual native time derivative: the comparison is
along a genuine real slice, even when the parameter lies on the native face. -/
theorem scalar_extension_time_derivative
    {f : ArcEndParameters → ℝ} {z : ArcEndParameters}
    {V : Set AmbientParameters} (hV : IsOpen V) (hzV : nativeEmbed z ∈ V)
    {F : AmbientParameters → ℝ}
    (hEq : ∀ w ∈ V, 0 ≤ w.2 → F w = f (nativeClamp w)) :
    deriv (fun t => F ((t,z.1.2),(z.2:ℝ))) z.1.1 = timeDerivative f z := by
  have hpath : Continuous (fun t : ℝ => (((t,z.1.2),(z.2:ℝ)) : AmbientParameters)) := by
    fun_prop
  have heq : (fun t => F ((t,z.1.2),(z.2:ℝ))) =ᶠ[𝓝 z.1.1]
      (fun t => f (realTimeSlice z t)) := by
    filter_upwards [hpath.continuousAt.preimage_mem_nhds (hV.mem_nhds hzV)] with t ht
    rw [hEq _ ht z.2.property.1]
    congr 1
    change nativeClamp (nativeEmbed (realTimeSlice z t)) = realTimeSlice z t
    exact nativeClamp_embed _
  exact heq.deriv_eq

end Poincare4D.ActualOpenHalfhandleFootPairChart
