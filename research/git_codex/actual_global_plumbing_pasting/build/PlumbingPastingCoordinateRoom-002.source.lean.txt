import PlumbingPastingRooms
import PlumbingPastingConvex
import PlumbingPastingBumps
import PlumbingPastingFinite
import GlobalPlumbingConsumers

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Metric Topology Bundle
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualGlobalPlumbingPasting
open CoreReembedding.WhitneyGeneralPosition ManifoldRelativeImmersion
open ActualDoublePointNormalForm ActualImmersionNormalFrame ActualImmersionSelfPairs
open ActualImmersedNormalThickening ActualDoublePointPlumbing
open ActualFinitePlumbingRooms OriginalRawGenericWhitneyFilling

open ActualGlobalPlumbingCompatibility
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
  {d : ℂ → X} {S : Set ℂ}

/-- Genuine joint coordinate-smoothness room for old H in the SAME chart.
The raw inputs are the produced free immersion and its actual center source. -/
theorem actual_joint_coordinate_room (F : FreeImmersion d S) (x : ℂ)
    (hx : x∈F.Omega) (c : PartialDiffeomorph JFour ICoord X Ambient ∞)
    (hs : d x∈c.source) :
    ∃ δ : ℝ, 0<δ ∧
      MapsTo (fun p : Ambient=>(x+p.1,p.2)) (openPolydisk δ)
        (F.Omega ×ˢ ball (0:ℂ) F.rho) ∧
      MapsTo (fun p : Ambient=>F.H (x+p.1,p.2)) (openPolydisk δ) c.source ∧
      ContDiffOn ℝ ∞ (fun p : Ambient=>c (F.H (x+p.1,p.2))) (openPolydisk δ) := by
  let V : Set Ambient := F.Omega ×ˢ ball (0:ℂ) F.rho
  let W : Set Ambient := V ∩ F.H ⁻¹' c.source
  have hV : IsOpen V := F.open_Omega.prod isOpen_ball
  have hW : IsOpen W := by
    apply isOpen_iff_mem_nhds.mpr
    rintro p ⟨hp,hpc⟩
    have hHc := (F.smooth.contMDiffAt (hV.mem_nhds hp)).continuousAt
    filter_upwards [hV.mem_nhds hp,hHc (c.open_source.mem_nhds hpc)] with q hq hqc
    exact ⟨hq,hqc⟩
  have h0 : (x,0)∈W := by
    refine ⟨⟨hx,mem_ball_self F.rho_pos⟩,?_⟩
    change F.H (x,0)∈c.source
    rw [F.zero x hx]
    exact hs
  let shift : Ambient → Ambient := fun p=>(x+p.1,p.2)
  have hshift : ContDiff ℝ ∞ shift := (contDiff_const.add contDiff_fst).prodMk contDiff_snd
  have hcenter : shift (0:Ambient)=(x,0) := by ext <;> simp [shift]
  have hnear : shift ⁻¹' W∈𝓝 (0:Ambient) :=
    hshift.continuous.continuousAt (by rw [hcenter]; exact hW.mem_nhds h0)
  obtain ⟨δ,hδ,hsub⟩ := Metric.mem_nhds_iff.mp hnear
  have hpoly : MapsTo shift (openPolydisk δ) W := by
    intro p hp
    apply hsub
    change max (dist p.1 0) (dist p.2 0)<δ
    exact max_lt hp.1 hp.2
  have hn : ContMDiffOn (IPlane.prod IPlane) ICoord ∞ (c ∘ F.H) W :=
    c.contMDiffOn.comp (F.smooth.mono (fun _ hp=>hp.1)) (fun _ hp=>hp.2)
  have hc : ContDiffOn ℝ ∞ (c ∘ F.H) W := by
    unfold IPlane at hn
    rw [←modelWithCornersSelf_prod,chartedSpaceSelf_prod] at hn
    exact hn.contDiffOn
  refine ⟨δ,hδ,fun p hp=>(hpoly hp).1,fun p hp=>(hpoly hp).2,?_⟩
  have hh := hc.comp hshift.contDiffOn hpoly
  simpa only [Function.comp_apply,shift] using! hh

/-- Normalize a genuinely smooth normed parameter map to the ORIGINAL product
source atlas used by the native pasting supplier. -/
theorem normed_smooth_on_to_product {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (g : Ambient → V) (U : Set Ambient) (hg : ContDiffOn ℝ ∞ g U) :
    ContMDiffOn (IPlane.prod IPlane) 𝓘(ℝ,V) ∞ g U := by
  unfold IPlane
  rw [←modelWithCornersSelf_prod,chartedSpaceSelf_prod]
  exact hg.contMDiffOn

end Poincare4D.ActualGlobalPlumbingPasting
