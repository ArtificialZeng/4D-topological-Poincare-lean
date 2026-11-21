import A9XStatementsR32
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft

noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false
open Set Topology
open scoped Manifold ContDiff
namespace Poincare4D.A9X
open PlacementContractR3 Thm51Rows34 Thm51Rows34.R2
open FiniteBranchingPlumbingTower (LevelTree)

theorem stageCoreSheet_regular {Q : LevelTree} {S : SmoothStage Q 2}
    {C : OrientedCharts FourSpace (Handle Q)} (hc : RootChartsCompatible S C)
    {f : C(Plane,Complement Q)}
    (I : ImmersedSurface (complementAmbient (SpinesR3Assembly.finiteSpines Q 2) 1 C) f)
    (z : Plane) (hz : z ∈ I.source.regular) :
    letI := S.charts
    ∀ (φ : PartialDiffeomorph 𝓘(ℝ,FourSpace) (𝓡∂ 4) FourSpace (Stage Q 2) ∞)
      (w : FourSpace), w ∈ φ.source → φ w = (f z).val →
      let s := I.source.chart z
      let p := s z
      let N := fun x => φ.symm (f (s.symm x)).val
      ContDiffAt ℝ ∞ N p ∧ Function.Injective (fderiv ℝ N p) := by
  letI := S.charts
  letI := S.manifold
  intro φ w hw he
  let s := I.source.chart z
  let p := s z
  have hzs : z ∈ s.source := I.source.mem_source z hz
  have hp : p ∈ s.target := s.map_source hzs
  let G : Plane → Stage Q 2 := fun x => (f (s.symm x)).val
  have hG : G p = (f z).val := by
    change (f (s.symm (s z))).val = _
    rw [s.left_inv hzs]
  have hGc : ContinuousAt G p :=
    (continuous_subtype_val.comp f.continuous).continuousAt.comp (s.continuousAt_symm hp)
  let j := φ.toOpenPartialHomeomorph
  have hjs : w ∈ j.source := hw
  have hjp : G p ∈ j.target := by
    rw [hG,← he]
    exact j.map_source hjs
  let N : Plane → FourSpace := j.symm ∘ G
  have hN : N p = w := by
    change j.symm (G p) = w
    rw [hG,← he]
    exact j.left_inv hjs
  have hNc : ContinuousAt N p := (j.continuousAt_symm hjp).comp hGc
  let P : Stage Q 2 → FourSpace := fun x => C.chart (f z).val.val x.val
  let H : FourSpace → FourSpace := P ∘ φ
  let A := sheetCoordinates (complementAmbient (SpinesR3Assembly.finiteSpines Q 2) 1 C)
    I.source f z (f z)
  have hregular : (f z).val.val ∈ C.regular := I.image_regular z hz
  obtain ⟨hPs,hPb⟩ := hc (f z).val hregular
  have hPs' : ContMDiffAt (𝓡∂ 4) 𝓘(ℝ,FourSpace) ∞ P (φ w) := he.symm ▸ hPs
  have hφ := φ.isLocalDiffeomorphAt 𝓘(ℝ,FourSpace) (𝓡∂ 4) ∞ hw
  have hHs : ContDiffAt ℝ ∞ H w := contMDiffAt_iff_contDiffAt.mp (hPs'.comp w hφ.contMDiffAt)
  have hiM : Function.Injective
      (mfderiv 𝓘(ℝ,FourSpace) 𝓘(ℝ,FourSpace) H w) := by
    rw [mfderiv_comp w (hPs'.mdifferentiableAt (by simp)) (hφ.mdifferentiableAt (by simp))]
    exact (show Function.Injective (mfderiv (𝓡∂ 4) 𝓘(ℝ,FourSpace) P (φ w)) from
      he.symm ▸ hPb.1).comp (hφ.isInvertible_mfderiv (by simp)).injective
  rw [mfderiv_eq_fderiv] at hiM
  let L := (LinearEquiv.ofBijective (fderiv ℝ H w).toLinearMap
    ⟨hiM,LinearMap.injective_iff_surjective.mp hiM⟩).toContinuousLinearEquiv
  have hdH : HasFDerivAt H (L : FourSpace →L[ℝ] FourSpace) w :=
    (hHs.differentiableAt (by simp)).hasFDerivAt
  have hAs : ContDiffAt ℝ ∞ A p := I.smooth z hz
  have hHA : H ∘ N =ᶠ[𝓝 p] A := by
    have ht : ∀ᶠ x in 𝓝 p, G x ∈ j.target := hGc.preimage_mem_nhds (j.open_target.mem_nhds hjp)
    filter_upwards [ht] with x hx
    change P (j (j.symm (G x))) = P (G x)
    rw [j.right_inv hx]
  have hAp : A p = H w := by
    have h := hHA.self_of_nhds
    change H (N p) = A p at h
    rw [hN] at h
    exact h.symm
  have hnonzero : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  let e := hHs.toOpenPartialHomeomorph H hdH hnonzero
  have heSrc : w ∈ e.source := hHs.mem_toOpenPartialHomeomorph_source hdH hnonzero
  have hEvent : N =ᶠ[𝓝 p] e.symm ∘ A := by
    have ht : ∀ᶠ x in 𝓝 p, N x ∈ e.source :=
      hNc.preimage_mem_nhds (e.open_source.mem_nhds (hN.symm ▸ heSrc))
    filter_upwards [ht,hHA] with x hx hy
    change N x = e.symm (A x)
    change e (N x) = A x at hy
    rw [← hy,e.left_inv hx]
  refine ⟨?_,?_⟩
  · have hsInv : ContDiffAt ℝ ∞ e.symm (A p) := by
      rw [hAp]
      exact hHs.to_localInverse hdH hnonzero
    exact (hsInv.comp p hAs).congr_of_eventuallyEq hEvent
  · have hdH' : HasFDerivAt H (L : FourSpace →L[ℝ] FourSpace) (N p) := hN.symm ▸ hdH
    have hdN := HasFDerivAt.of_comp_of_leftInverse (f'symm := (L.symm : FourSpace →L[ℝ] FourSpace))
      hNc hdH' (hAs.differentiableAt (by simp)).hasFDerivAt hHA L.symm_apply_apply
    change Function.Injective (fderiv ℝ N p)
    rw [hdN.fderiv]
    exact L.symm.injective.comp (I.rank_two z hz)

end Poincare4D.A9X
