import H2JBottomDepth
import H2JFieldChart
import A2XSmooth

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.H2J
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open H2F H2L A2X NativeComparisonTransport DifferentialGeometry.Manifold DifferentialGeometry.Topology

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

private local instance widthTwo_lt : Fact ((0 : ℝ) < 2) := ⟨by norm_num⟩

def bottomSlice (U : Opens P) {b : ℝ} (hb : 0 < b) (hb' : b ≤ 1/4) (p : P) : W U :=
  bottomStrip U (p,⟨4*b,by constructor <;> linarith⟩)

theorem bottomSlice_level {b : ℝ} (hb : 0 < b) (hb' : b ≤ 1/4) (p : P) :
    level U (bottomSlice U hb hb' p) = b/2 := by change 4*b/8 = b/2; ring

theorem bottomSlice_smooth {b : ℝ} (hb : 0 < b) (hb' : b ≤ 1/4) :
    ContMDiff 𝓘(ℝ,Euclidean4) nativeModel ∞ (bottomSlice U hb hb') :=
  (bottomStrip_smooth U).comp (contMDiff_id.prodMk contMDiff_const)

theorem level_smooth : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ (level U) :=
  contMDiff_subtypeVal_Icc.comp
    (contMDiff_snd.comp (contMDiff_subtype_val (U := CappedBoundary.cappedOpen U)))

theorem bottomSlice_read {b : ℝ} (hb : 0 < b) (hb' : b ≤ 1/4) (p : P) :
    bottomPreimage b (bottomSlice U hb hb' p) = bottom (U : Set P) p := by
  have he : 2*level U (bottomSlice U hb hb' p)-b = 0 := by rw [bottomSlice_level]; ring
  apply Subtype.ext
  apply Prod.ext
  · rfl
  apply Subtype.ext
  change max 0 (min (1/2) (2*level U (bottomSlice U hb hb' p)-b)) = 0
  rw [he]
  norm_num

private theorem rank_of_horizontal {G : ShellE → ℝ} {z : ShellE} (hG : DifferentiableAt ℝ G z)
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

/-- The globally extended cut function still has independent differential
from level at each point of the actual pushed bottom ridge. -/
theorem local_bottom_inward {b : ℝ} (hb : 0 < b) (hb' : b ≤ 1/4)
    {f F : W U → ℝ} (hF : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ F)
    (hread : EqOn F (f ∘ bottomPreimage b) (bottomReadBand (U := U) b))
    (p : P) (hr : ¬ Morse.IsCriticalPointAt 𝓘(ℝ,Euclidean4) (f ∘ bottom (U : Set P)) p) :
    LocalInwardFields F (fun x => level U x - b/2) {bottomSlice U hb hb' p} := by
  let j := bottomSlice U hb hb'
  let x := j p
  have jLev (q : P) : level U (j q) = b/2 := bottomSlice_level hb hb' q
  have hxs : nativeModel.IsInteriorPoint x := nativeInterior_of_strict_level x
    ⟨by rw [jLev]; linarith,by rw [jLev]; linarith⟩
  have hxlt : level U x < 1 := by rw [jLev]; linarith
  let E := interiorChart nativeModel ∞ x
  have hxE : x ∈ E.source := (mem_interiorChart_source_iff nativeModel ∞ x).2 hxs
  let G : ShellE → ℝ := F ∘ E.symm
  let z := E x
  have hz : z ∈ E.target := E.map_source hxE
  have hGs : ContDiffOn ℝ ∞ G E.target := contMDiffOn_iff_contDiffOn.mp
    (hF.comp_contMDiffOn E.symm.contMDiffOn)
  have hGd : DifferentiableAt ℝ G z := (hGs.contDiffAt (E.open_target.mem_nhds hz)).differentiableAt (by simp)
  let k := E ∘ j
  have hk : MDifferentiableAt 𝓘(ℝ,Euclidean4) shellEuclidean k p :=
    ((E.contMDiffOn.contMDiffAt (E.open_source.mem_nhds hxE)).comp p
      (bottomSlice_smooth hb hb' p)).mdifferentiableAt (by simp)
  have hj : ∀ᶠ q in 𝓝 p, j q ∈ E.source :=
    (bottomSlice_smooth (U := U) hb hb').continuous.continuousAt (E.open_source.mem_nhds hxE)
  have heq : G ∘ k =ᶠ[𝓝 p] f ∘ bottom (U : Set P) := by
    filter_upwards [hj] with q hq
    change F (E.symm (E (j q))) = f (bottom (U : Set P) q)
    have h1 : E.symm.toPartialEquiv (E (j q)) = j q := E.left_inv hq
    rw [h1]
    have hqBand : j q ∈ bottomReadBand (U := U) b := by
      change level U (j q) ∈ Icc (b/2) (3*b/4)
      rw [jLev]
      exact ⟨le_rfl,by linarith⟩
    exact (hread hqBand).trans (congrArg f (bottomSlice_read hb hb' q))
  have hnorm : shellNormal ∘ k =ᶠ[𝓝 p] fun _ => b/2 := by
    filter_upwards [hj] with q hq
    change shellNormal (extChartAt nativeModel x (j q)) = b/2
    rw [extChart_left_depth x (j q) hxlt,jLev]
  let D := mfderiv 𝓘(ℝ,Euclidean4) shellEuclidean k p
  have pull {a a' : P → ℝ} (h : a =ᶠ[𝓝 p] a') :
      mvfderiv 𝓘(ℝ,Euclidean4) a p = mvfderiv 𝓘(ℝ,Euclidean4) a' p := by
    apply ContinuousLinearMap.ext
    intro v
    exact congrArg (fun L : Euclidean4 →L[ℝ] ℝ => L v)
      (h.mfderiv_eq (I := 𝓘(ℝ,Euclidean4)) (I' := 𝓘(ℝ)))
  have hGcomp : mvfderiv 𝓘(ℝ,Euclidean4) (f ∘ bottom (U : Set P)) p = (fderiv ℝ G z).comp D := by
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
    exact rank_of_horizontal hGd (congrArg (fun L : Euclidean4 →L[ℝ] ℝ => L v) hNcomp) hv
  obtain ⟨Φ,hzΦ,hΦT,hΦ⟩ := e1a_pair_coordinates E.open_target hz hGs hpair
    (ContinuousLinearEquiv.refl ℝ ℝ)
  let Ψ := E.trans Φ
  have hxΨ : x ∈ Ψ.source := ⟨hxE,hzΦ⟩
  have hΨ (y : W U) (hy : y ∈ Ψ.source) : (F y,level U y-b/2) = cornerDepths (Ψ y)+(0,-b/2) := by
    have hyE : y ∈ E.source := hy.1
    have hyΦ : E y ∈ Φ.source := hy.2
    have ht := hΦ (E y) hyΦ
    have he : E.symm.toPartialEquiv (E y) = y := E.left_inv hyE
    apply Prod.ext
    · change F y = (Φ (E y)).1 0 + 0
      rw [add_zero,ht.1]
      exact (congrArg F he).symm
    · change level U y-b/2 = (Φ (E y)).2 0 + -b/2
      rw [ht.2]
      change level U y-b/2 = shellNormal (extChartAt nativeModel x y)+ -b/2
      rw [extChart_left_depth x y hxlt]
      ring
  obtain ⟨V,hV,hvv⟩ := localInward_affineChart hF (level_smooth.sub contMDiff_const) Ψ 0 (-b/2) hΨ
  intro y hy
  have he : y = x := hy
  subst y
  exact ⟨Ψ.source,Ψ.open_source.mem_nhds hxΨ,V,hV,hvv⟩

end Poincare4D.H2J
