import H1I3SignedTipNormalJets
import H1I3PathPeriodization

noncomputable section
open Set Function Filter Topology
open scoped Manifold ContDiff
namespace Poincare4D.H1.Handle.I3RelativeNormal
open DifferentialGeometry.Topology I3NativePeriodic

/-- A genuine matching over the open seam permits smooth descent of an
entire bundle-valued angular read. -/
theorem smooth_circle_descent_of_matching_turn
    {F H M : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H]
    [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ F H}
    (f : ℝ → M) {δ : ℝ} (hδ : 0 < δ) (hδ₁ : δ < 1)
    (hf : ContMDiffOn 𝓘(ℝ) I ∞ f (Ioo (-δ) (1+δ)))
    (hm : ∀ t ∈ Ioo (-δ) δ, f (t+1) = f t) :
    ∃ g : Circle1 → M, ContMDiff 𝓘(ℝ) I ∞ g ∧
      EqOn (g ∘ circleParam) f (Ioo (-δ) (1+δ)) := by
  let g := AddCircle.liftIco 1 0 f
  have hmain {t : ℝ} (ht : t ∈ Ico (0:ℝ) 1) : g (circleParam t) = f t :=
    AddCircle.liftIco_zero_coe_apply ht
  have hs (t : ℝ) : circleParam (t+1) = circleParam t := by
    change ((t+1 : ℝ) : AddCircle (1:ℝ)) = (t : AddCircle (1:ℝ))
    simp
  have hEq : EqOn (g ∘ circleParam) f (Ioo (-δ) (1+δ)) := by
    intro t ht
    by_cases hp : 0 ≤ t
    · by_cases h1 : t < 1
      · exact hmain ⟨hp,h1⟩
      have ht' : t-1 ∈ Ioo (-δ) δ := ⟨by linarith,by linarith [ht.2]⟩
      have ht'' : t-1 ∈ Ico (0:ℝ) 1 := ⟨by linarith,by linarith [ht'.2]⟩
      have he := hs (t-1)
      rw [sub_add_cancel] at he
      have h := hm (t-1) ht'
      rw [sub_add_cancel] at h
      exact (congrArg g he).trans ((hmain ht'').trans h.symm)
    · have ht' : t ∈ Ioo (-δ) δ := ⟨ht.1,by linarith⟩
      have ht'' : t+1 ∈ Ico (0:ℝ) 1 := ⟨by linarith [ht.1],by linarith⟩
      exact (congrArg g (hs t).symm).trans ((hmain ht'').trans (hm t ht'))
  refine ⟨g,?_,hEq⟩
  apply AddCircle.isLocalDiffeomorph_coe.contMDiff_of_comp_of_surjective
    QuotientAddGroup.mk_surjective
  intro x
  let u := (AddCircle.equivIco 1 0 (circleParam x)).val
  have hu : u ∈ Ico (0:ℝ) 1 := by
    simpa only [zero_add] using (AddCircle.equivIco 1 0 (circleParam x)).property
  have he : circleParam x = circleParam u := (AddCircle.coe_equivIco (y := circleParam x)).symm
  obtain ⟨n,hn⟩ := circleParam_eq_implies_integer he
  have hperiod : Periodic circleParam 1 := hs
  have hper (t : ℝ) : circleParam (t+(n:ℝ)) = circleParam t := by
    simpa [zsmul_eq_mul] using hperiod.zsmul n t
  have hU : u ∈ Ioo (-δ) (1+δ) := ⟨by linarith [hu.1],by linarith [hu.2]⟩
  let T (y : ℝ) := y+(n:ℝ)
  have hTx : T x = u := by dsimp [T]; linarith
  have ht : ContMDiffAt 𝓘(ℝ) 𝓘(ℝ) ∞ T x :=
    (contDiff_id.add (contDiff_const : ContDiff ℝ ∞ fun _ : ℝ => (n:ℝ))).contMDiff.contMDiffAt
  have h : ContMDiffAt 𝓘(ℝ) I ∞ (f ∘ T) x :=
    (hf.contMDiffAt (isOpen_Ioo.mem_nhds hU)).comp_of_eq ht hTx
  apply h.congr_of_eventuallyEq
  have hnh : ∀ᶠ y in 𝓝 x, T y ∈ Ioo (-δ) (1+δ) :=
    ht.continuousAt.preimage_mem_nhds (hTx ▸ isOpen_Ioo.mem_nhds hU)
  filter_upwards [hnh] with y hy
  exact (congrArg g (hper y).symm).trans (hEq hy)

end Poincare4D.H1.Handle.I3RelativeNormal
