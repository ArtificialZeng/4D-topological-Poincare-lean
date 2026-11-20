import I3CRelativeChart
import DifferentialGeometry.Topology.Manifold.InteriorCoordinates
import Mathlib.Analysis.Normed.Module.Ball.Pointwise

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Filter Metric Topology
open scoped ContDiff Manifold

namespace Poincare4D.H1.Handle.I3C

private def radialRead (r : ℝ) (z : ℂ) : ℂ :=
  (r / max r ‖z‖) • z

private theorem radialRead_continuous {r : ℝ} (hr : 0 < r) : Continuous (radialRead r) :=
  (continuous_const.div (continuous_const.max continuous_norm)
    (fun x => (hr.trans_le (le_max_left r ‖x‖)).ne')).smul continuous_id

private theorem radialRead_eq {r : ℝ} (hr : 0 < r) {z : ℂ}
    (hz : z ∈ closedBall (0 : ℂ) r) : radialRead r z = z := by
  rw [radialRead,max_eq_left (mem_closedBall_zero_iff.mp hz),div_self hr.ne',one_smul]

private theorem radialRead_mem {r : ℝ} (hr : 0 < r) (z : ℂ) :
    radialRead r z ∈ closedBall (0 : ℂ) r := by
  have hMax : 0 < max r ‖z‖ := hr.trans_le (le_max_left _ _)
  rw [mem_closedBall_zero_iff,radialRead,norm_smul,Real.norm_eq_abs,abs_of_nonneg
    (div_nonneg hr.le hMax.le)]
  calc
    r / max r ‖z‖ * ‖z‖ ≤ r / max r ‖z‖ * max r ‖z‖ :=
      mul_le_mul_of_nonneg_left (le_max_right _ _) (div_nonneg hr.le hMax.le)
    _ = r := div_mul_cancel₀ _ hMax.ne'

private theorem mapsTo_of_pointwise_close {K : Set ℂ} (hK : IsCompact K)
    {f : ℂ → FiveSpace} (hf : Continuous f) {A : Set FiveSpace}
    (hA : IsOpen A) (h : MapsTo f K A) :
    ∃ ε > 0, ∀ {g : ℂ → FiveSpace},
      (∀ z ∈ K, dist (g z) (f z) < ε) → MapsTo g K A := by
  obtain ⟨ε,hε,hsub⟩ := (hK.image hf).exists_thickening_subset_open hA (image_subset_iff.mpr h)
  refine ⟨ε,hε,?_⟩
  intro g hg z hz
  apply hsub
  rw [thickening_eq_biUnion_ball]
  exact mem_iUnion₂.mpr ⟨f z,mem_image_of_mem f hz,hg z hz⟩

private theorem model_mfderiv_eq_of_eventuallyEq {E E' H H' M M' : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [TopologicalSpace H] [TopologicalSpace H'] [TopologicalSpace M] [ChartedSpace H M]
    [TopologicalSpace M'] [ChartedSpace H' M'] {I : ModelWithCorners ℝ E H}
    {J : ModelWithCorners ℝ E' H'} {f g : M → M'} {z : M} (h : f =ᶠ[𝓝 z] g) :
    @Eq (E →L[ℝ] E') (mfderiv I J f z) (mfderiv I J g z) := by
  ext v
  exact congrArg (fun L : E →L[ℝ] E' => L v) (h.mfderiv_eq (I := I) (I' := J))

section
open DifferentialGeometry.Topology.Manifold
variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Pull the chart result back to an actual manifold, keeping the entire
exterior of a smaller disk and controlling the image in any specified open
side. The hypothesis says the original closed disk is read in one chart. -/
theorem relative_disk_of_partialDiffeomorph (d : PartialDiffeomorph I 𝓘(ℝ,E) M E ∞)
    (e : E ≃L[ℝ] FiveSpace) (f : ℂ → M) (hf : Continuous f)
    {A : Set M} (hA : IsOpen A) (hSafe : MapsTo f (ball 0 1) A)
    (hChart : MapsTo f (closedBall 0 1) d.source)
    {r : ℝ} (hr : 0 ≤ r) (hr₁ : r < 1)
    (hSmooth : ContMDiffOn 𝓘(ℝ,ℂ) I ∞ f {z | r < ‖z‖})
    (hInj : InjOn f (closedBall 0 1 ∩ {z | r < ‖z‖}))
    (hRank : ∀ z ∈ closedBall 0 1 ∩ {z | r < ‖z‖},
      Injective (mfderiv 𝓘(ℝ,ℂ) I f z)) :
    ∃ (r' : ℝ) (g : ℂ → M), r < r' ∧ r' < 1 ∧ ContMDiff 𝓘(ℝ,ℂ) I ∞ g ∧
      InjOn g (closedBall 0 1) ∧
      (∀ z ∈ closedBall 0 1, Injective (mfderiv 𝓘(ℝ,ℂ) I g z)) ∧
      MapsTo g (ball 0 1) A ∧ EqOn g f {z | r' < ‖z‖} := by
  obtain ⟨δ,hδ,hδsub⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_cthickening_subset_open
    (d.open_source.preimage hf) hChart
  rw [cthickening_closedBall hδ.le zero_le_one] at hδsub
  let R := δ + 1
  have hR : 1 < R := by dsimp [R]; linarith
  have hR₀ := zero_lt_one.trans hR
  let c (z : ℂ) : FiveSpace := e (d (f (radialRead R z)))
  let V : Set FiveSpace := e.symm ⁻¹' d.target
  have hV : IsOpen V := d.open_target.preimage e.symm.continuous
  have hc : Continuous c := by
    apply e.continuous.comp
    exact d.contMDiffOn.continuousOn.comp_continuous (hf.comp (radialRead_continuous hR₀))
      (fun _ => hδsub (radialRead_mem hR₀ _))
  have hC (z : ℂ) (hz : z ∈ closedBall 0 R) : c z = e (d (f z)) := by
    simp [c,radialRead_eq hR₀ hz]
  have hcMap : MapsTo c (closedBall 0 1) V := by
    intro z hz
    change e.symm (c z) ∈ d.target
    rw [hC z (closedBall_subset_closedBall hR.le hz),e.symm_apply_apply]
    exact d.map_source (hChart hz)
  have hwSmooth : ContMDiffOn 𝓘(ℝ,ℂ) 𝓘(ℝ,FiveSpace) ∞
      (fun z => e (d (f z))) ({z | r < ‖z‖} ∩ ball 0 R) :=
    e.toContinuousLinearMap.contDiff.contMDiff.comp_contMDiffOn (d.contMDiffOn.comp (hSmooth.mono inter_subset_left)
      (fun _ hz => hδsub (ball_subset_closedBall hz.2)))
  have hcSmooth : ContDiffOn ℝ ∞ c ({z | r < ‖z‖} ∩ ball 0 R) :=
    contMDiffOn_iff_contDiffOn.mp (hwSmooth.congr (fun _ hz => hC _ (ball_subset_closedBall hz.2)))
  let fromCoord : FiveSpace → M := d.symm ∘ e.symm
  let toCoord : M → FiveSpace := e ∘ d
  have hFrom : ContMDiffOn 𝓘(ℝ,FiveSpace) I ∞ fromCoord V :=
    d.symm.contMDiffOn.comp e.symm.toContinuousLinearMap.contDiff.contMDiff.contMDiffOn (fun _ h => h)
  have hTo : ContMDiffOn I 𝓘(ℝ,FiveSpace) ∞ toCoord d.source :=
    e.toContinuousLinearMap.contDiff.contMDiff.comp_contMDiffOn d.contMDiffOn
  have hToFrom {x : FiveSpace} (hx : x ∈ V) : toCoord (fromCoord x) = x := by
    change e (d (d.symm (e.symm x))) = x
    exact (congrArg e (d.right_inv hx)).trans (e.apply_symm_apply x)
  have hFromTo {x : M} (hx : x ∈ d.source) : fromCoord (toCoord x) = x := by
    change d.symm (e.symm (e (d x))) = x
    rw [e.symm_apply_apply]
    exact d.left_inv hx
  have hLeft {z : ℂ} (hz : z ∈ closedBall 0 1) : fromCoord (c z) = f z := by
    rw [hC z (closedBall_subset_closedBall hR.le hz)]
    exact hFromTo (hChart hz)
  have hci : InjOn c (closedBall 0 1 ∩ {z | r < ‖z‖}) := by
    intro x hx y hy he
    exact hInj hx hy ((hLeft hx.1).symm.trans ((congrArg fromCoord he).trans (hLeft hy.1)))
  have hcRank (z : ℂ) (hz : z ∈ closedBall 0 1 ∩ {z | r < ‖z‖}) :
      Injective (fderiv ℝ c z) := by
    let G := {w : ℂ | r < ‖w‖} ∩ ball 0 R
    have hG : IsOpen G := (isOpen_lt continuous_const continuous_norm).inter isOpen_ball
    have hzg : z ∈ G := ⟨hz.2,closedBall_subset_ball hR hz.1⟩
    have heq : f =ᶠ[𝓝 z] fromCoord ∘ c := by
      filter_upwards [hG.mem_nhds hzg] with w hw
      change f w = fromCoord (c w)
      rw [hC w (ball_subset_closedBall hw.2)]
      exact (hFromTo (hδsub (ball_subset_closedBall hw.2))).symm
    have h1 := ((hcSmooth z hzg).contDiffAt (hG.mem_nhds hzg)).differentiableAt (by simp)
    have h2 : MDifferentiableAt 𝓘(ℝ,FiveSpace) I fromCoord (c z) := ((hFrom _ (hcMap hz.1)).contMDiffAt (hV.mem_nhds (hcMap hz.1))).mdifferentiableAt
      (by simp)
    have hChain := mfderiv_comp z h2 h1.mdifferentiableAt
    rw [← model_mfderiv_eq_of_eventuallyEq heq] at hChain
    intro x y hxy
    have he (u : ℂ) : mfderiv 𝓘(ℝ,ℂ) I f z u =
        mfderiv 𝓘(ℝ,FiveSpace) I fromCoord (c z) (fderiv ℝ c z u) :=
      congrArg (fun L : ℂ →L[ℝ] E => L u) (hChain.trans (by
        rw [mfderiv_eq_fderiv]))
    exact hRank z hz ((he x).trans ((congrArg
      (fun v : FiveSpace => mfderiv 𝓘(ℝ,FiveSpace) I fromCoord (c z) v) hxy).trans (he y).symm))
  let a := (r + 1) / 2
  have ha : a < 1 := by dsimp [a]; linarith
  let V' := V ∩ fromCoord ⁻¹' A
  have hV' : IsOpen V' :=
    hFrom.continuousOn.isOpen_inter_preimage hV hA
  have hcV' : MapsTo c (closedBall 0 a) V' := by
    intro z hz
    have hz₁ := closedBall_subset_closedBall ha.le hz
    refine ⟨hcMap hz₁,?_⟩
    change fromCoord (c z) ∈ A
    rw [hLeft hz₁]
    exact hSafe (closedBall_subset_ball ha hz)
  obtain ⟨ε₁,hε₁,buf₁⟩ := mapsTo_of_pointwise_close (isCompact_closedBall 0 1) hc hV hcMap
  obtain ⟨ε₂,hε₂,buf₂⟩ := mapsTo_of_pointwise_close (isCompact_closedBall 0 a) hc hV' hcV'
  obtain ⟨r',k,hrr,hr',heR,hk,hki,hkR,hClose,hEq⟩ :=
    relative_chart_embedding_of_local_disk_seed c hc hr hr₁ hR (lt_min hε₁ hε₂) hcSmooth hci hcRank
  have hkm : MapsTo k (closedBall 0 1) V :=
    buf₁ (fun z hz => (hClose z hz).trans_le (min_le_left _ _))
  have hkm' : MapsTo k (closedBall 0 a) V' :=
    buf₂ (fun z hz => (hClose z (closedBall_subset_closedBall ha.le hz)).trans_le (min_le_right _ _))
  let g (z : ℂ) : M := if ‖z‖ < 1 then fromCoord (k z) else f z
  have hBelow (z : ℂ) (hz : ‖z‖ < 1) : g =ᶠ[𝓝 z] fromCoord ∘ k := by
    filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hz] with w hw
    exact ite_eq_left hw
  have hAbove (z : ℂ) (hz : r' < ‖z‖) : g =ᶠ[𝓝 z] f := by
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hz] with w hw
    by_cases h : ‖w‖ < 1
    · have hBall : w ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.mpr h.le
      exact (ite_eq_left h).trans ((congrArg fromCoord (hEq ⟨hBall, hw.le⟩)).trans (hLeft hBall))
    · exact ite_eq_right h
  have hgEq (z : ℂ) (hz : z ∈ closedBall 0 1) : g z = fromCoord (k z) := by
    by_cases h : ‖z‖ < 1
    · exact ite_eq_left h
    · exact (ite_eq_right h).trans ((hLeft hz).symm.trans
        (congrArg fromCoord (hEq ⟨hz,hr'.le.trans (le_of_not_gt h)⟩).symm))
  refine ⟨r',g,hrr,hr',?_,?_,?_,?_,?_⟩
  · intro z
    by_cases hz : ‖z‖ < 1
    · exact (((hFrom _ (hkm (mem_closedBall_zero_iff.mpr hz.le))).contMDiffAt
        (hV.mem_nhds (hkm (mem_closedBall_zero_iff.mpr hz.le)))).comp z
          hk.contMDiff.contMDiffAt).congr_of_eventuallyEq (hBelow z hz)
    · have ho : IsOpen {w : ℂ | r < ‖w‖} := isOpen_lt continuous_const continuous_norm
      have hz' := hr'.trans_le (le_of_not_gt hz)
      exact ((hSmooth z (hrr.trans hz')).contMDiffAt (ho.mem_nhds (hrr.trans hz'))).congr_of_eventuallyEq
        (hAbove z hz')
  · intro x hx y hy hxy
    rw [hgEq x hx,hgEq y hy] at hxy
    exact hki hx hy (((hToFrom (hkm hx)).symm.trans (congrArg toCoord hxy)).trans (hToFrom (hkm hy)))
  · intro z hz
    by_cases hp : ‖z‖ < 1
    · have hLoc := hBelow z hp
      have hO : IsOpen {w : ℂ | ‖w‖ < 1} := isOpen_lt continuous_norm continuous_const
      have hmG : MDifferentiableAt 𝓘(ℝ,FiveSpace) I fromCoord (k z) := ((hFrom _ (hkm hz)).contMDiffAt (hV.mem_nhds (hkm hz))).mdifferentiableAt (by simp)
      have hmH : MDifferentiableAt I 𝓘(ℝ,FiveSpace) toCoord (fromCoord (k z)) := ((hTo _ (d.map_target (hkm hz))).contMDiffAt
        (d.open_source.mem_nhds (d.map_target (hkm hz)))).mdifferentiableAt (by simp)
      have heq : k =ᶠ[𝓝 z] toCoord ∘ (fromCoord ∘ k) := by
        filter_upwards [hO.mem_nhds hp] with w hw
        exact (hToFrom (hkm (mem_closedBall_zero_iff.mpr hw.le))).symm
      have hCh := mfderiv_comp z hmH (MDifferentiableAt.comp z hmG ((ContDiff.differentiable hk (by simp) z).mdifferentiableAt))
      rw [← model_mfderiv_eq_of_eventuallyEq heq, ← model_mfderiv_eq_of_eventuallyEq hLoc] at hCh
      intro x y hxy
      have he (u : ℂ) : fderiv ℝ k z u =
          mfderiv I 𝓘(ℝ,FiveSpace) toCoord (fromCoord (k z)) (mfderiv 𝓘(ℝ,ℂ) I g z u) :=
        congrArg (fun L : ℂ →L[ℝ] FiveSpace => L u) ((by
          exact (mfderiv_eq_fderiv (f := k) (x := z)).symm :
          @Eq (ℂ →L[ℝ] FiveSpace) (fderiv ℝ k z) (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,FiveSpace) k z)).trans hCh)
      exact hkR z hz ((he x).trans ((congrArg
        (fun v : E => mfderiv I 𝓘(ℝ,FiveSpace) toCoord (fromCoord (k z)) v) hxy).trans (he y).symm))
    · have hz' := hr'.trans_le (le_of_not_gt hp)
      rw [model_mfderiv_eq_of_eventuallyEq (hAbove z hz')]
      exact hRank z ⟨hz,hrr.trans hz'⟩
  · intro z hz
    have hz₁ := ball_subset_closedBall hz
    by_cases h : z ∈ closedBall (0 : ℂ) a
    · rw [hgEq z hz₁]
      exact (hkm' h).2
    · have hgt : r' < ‖z‖ := by rw [heR]; exact lt_of_not_ge (fun he => h (mem_closedBall_zero_iff.mpr he))
      rw [(hAbove z hgt).eq_of_nhds]
      exact hSafe hz
  · exact fun z hz => (hAbove z hz).eq_of_nhds

end
end Poincare4D.H1.Handle.I3C
