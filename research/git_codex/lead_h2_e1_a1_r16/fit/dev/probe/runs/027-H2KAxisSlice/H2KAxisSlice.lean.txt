import H2JBottomField
import H2KAxisFields

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.H2K
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open H2F H2L H2J A2X NativeComparisonTransport DifferentialGeometry.Manifold DifferentialGeometry.Topology

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

private theorem rank_of_slice_horizontal {G : ShellE → ℝ} {z : ShellE} (hG : DifferentiableAt ℝ G z)
    {v : ShellE} (hN : shellNormal v = 0) (hv : fderiv ℝ G z v ≠ 0) :
    Surjective (fderiv ℝ (fun q => (G q,shellNormal q)) z) := by
  let L := fderiv ℝ G z
  have he : fderiv ℝ (fun q => (G q,shellNormal q)) z = L.prod shellNormal :=
    (hG.hasFDerivAt.prodMk shellNormal.hasFDerivAt).fderiv
  intro a
  let w : ShellE := (0,shellOne a.2)
  have hw : shellNormal w = a.2 := by simp [w]
  refine ⟨w+((a.1-L w)/L v) • v,?_⟩
  rw [he]
  apply Prod.ext
  · change L (w+((a.1-L w)/L v) • v) = a.1
    rw [map_add,map_smul]
    change L w + (a.1-L w)/L v*L v = a.1
    rw [div_mul_cancel₀ _ hv]
    ring
  · change shellNormal (w+((a.1-L w)/L v) • v) = a.2
    rw [map_add,map_smul,hN,hw,smul_zero,add_zero]

/-- A regular directional cut on a constant-level interior slice gives
local fields calibrated to the signed end coordinates. -/
theorem axis_from_slice (v : ℝ × ℝ) {S : Type} [TopologicalSpace S] [ChartedSpace Euclidean4 S]
    {f : W U → ℝ} (hf : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ f)
    (j : S → W U) (hjS : ContMDiff 𝓘(ℝ,Euclidean4) nativeModel ∞ j)
    {a : ℝ} (ha : a ∈ Ioo (0:ℝ) 1) (jLev : ∀ q, level U (j q) = a)
    (p : S) (hr : ¬ Morse.IsCriticalPointAt 𝓘(ℝ,Euclidean4) (f ∘ j) p) :
    LocalAxisFields f (fun x => level U x-a) v {j p} := by
  let x := j p
  have hxs : nativeModel.IsInteriorPoint x := nativeInterior_of_strict_level x (jLev p ▸ ha)
  have hxlt : level U x < 1 := jLev p ▸ ha.2
  let E := interiorChart nativeModel ∞ x
  have hxE : x ∈ E.source := (mem_interiorChart_source_iff nativeModel ∞ x).2 hxs
  let G : ShellE → ℝ := f ∘ E.symm
  let z := E x
  have hz : z ∈ E.target := E.map_source hxE
  have hGs : ContDiffOn ℝ ∞ G E.target := contMDiffOn_iff_contDiffOn.mp
    (hf.comp_contMDiffOn E.symm.contMDiffOn)
  have hGd : DifferentiableAt ℝ G z := (hGs.contDiffAt (E.open_target.mem_nhds hz)).differentiableAt (by simp)
  let k := E ∘ j
  have hk : MDifferentiableAt 𝓘(ℝ,Euclidean4) shellEuclidean k p :=
    ((E.contMDiffOn.contMDiffAt (E.open_source.mem_nhds hxE)).comp p
      (hjS p)).mdifferentiableAt (by simp)
  have hj : ∀ᶠ q in 𝓝 p, j q ∈ E.source :=
    hjS.continuous.continuousAt (E.open_source.mem_nhds hxE)
  have heq : G ∘ k =ᶠ[𝓝 p] f ∘ j := by
    filter_upwards [hj] with q hq
    exact congrArg f (E.left_inv hq)
  have hnorm : shellNormal ∘ k =ᶠ[𝓝 p] fun _ => a := by
    filter_upwards [hj] with q hq
    change shellNormal (extChartAt nativeModel x (j q)) = a
    rw [extChart_left_depth x (j q) hxlt,jLev]
  let D := mfderiv 𝓘(ℝ,Euclidean4) shellEuclidean k p
  have pull {g₁ g₂ : S → ℝ} (h : g₁ =ᶠ[𝓝 p] g₂) :
      mvfderiv 𝓘(ℝ,Euclidean4) g₁ p = mvfderiv 𝓘(ℝ,Euclidean4) g₂ p := by
    apply ContinuousLinearMap.ext
    intro v
    exact congrArg (fun L : Euclidean4 →L[ℝ] ℝ => L v)
      (h.mfderiv_eq (I := 𝓘(ℝ,Euclidean4)) (I' := 𝓘(ℝ)))
  have hGcomp : mvfderiv 𝓘(ℝ,Euclidean4) (f ∘ j) p = (fderiv ℝ G z).comp D := by
    have hc := mvfderiv_comp p hGd.mdifferentiableAt hk
    rw [mvfderiv_eq_fderiv] at hc
    exact (pull heq).symm.trans hc
  have hNcomp : shellNormal.comp D = 0 := by
    have hc := mvfderiv_comp p (shellNormal.differentiableAt (x := z)).mdifferentiableAt hk
    rw [mvfderiv_eq_fderiv,shellNormal.fderiv] at hc
    have ht := pull hnorm
    rw [mvfderiv_const] at ht
    exact hc.symm.trans ht
  have hpair : Surjective (fderiv ℝ (fun y => (G y,shellNormal y)) z) := by
    have hr' : (fderiv ℝ G z).comp D ≠ 0 := by
      rw [← hGcomp]
      exact hr
    obtain ⟨v,hv⟩ : ∃ v, fderiv ℝ G z (D v) ≠ 0 := by
      by_contra! hh
      exact hr' (ContinuousLinearMap.ext hh)
    exact rank_of_slice_horizontal hGd (congrArg (fun L : Euclidean4 →L[ℝ] ℝ => L v) hNcomp) hv
  obtain ⟨Φ,hzΦ,hΦT,hΦ⟩ := e1a_pair_coordinates E.open_target hz hGs hpair
    (ContinuousLinearEquiv.refl ℝ ℝ)
  let Ψ := E.trans Φ
  have hxΨ : x ∈ Ψ.source := ⟨hxE,hzΦ⟩
  have hread (y : W U) (hy : y ∈ Ψ.source) : (f y,level U y-a) = cornerDepths (Ψ y)+(0,-a) := by
    have hyE : y ∈ E.source := hy.1
    have hyΦ : E y ∈ Φ.source := hy.2
    have ht := hΦ (E y) hyΦ
    have he : E.symm.toPartialEquiv (E y) = y := E.left_inv hyE
    apply Prod.ext
    · change f y = (Φ (E y)).1 0 + 0
      rw [add_zero,ht.1]
      exact (congrArg f he).symm
    · change level U y-a = (Φ (E y)).2 0 + -a
      rw [ht.2]
      change level U y-a = shellNormal (extChartAt nativeModel x y)+ -a
      rw [extChart_left_depth x y hxlt]
      ring
  obtain ⟨V,hV,hvv⟩ := axis_affineChart v hf (level_smooth.sub contMDiff_const) Ψ 0 (-a) hread
  intro y hy
  have he : y = x := hy
  subst y
  exact ⟨Ψ.source,Ψ.open_source.mem_nhds hxΨ,V,hV,hvv⟩

end Poincare4D.H2K
