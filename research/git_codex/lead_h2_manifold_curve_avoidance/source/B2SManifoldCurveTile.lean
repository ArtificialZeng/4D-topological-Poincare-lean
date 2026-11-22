import B2SManifoldCurveParameters
import CompactParameterTube
import Mathlib.Geometry.Manifold.PartitionOfUnity

noncomputable section
open Set Function Filter Metric Topology
open scoped ContDiff Manifold

namespace Poincare4D.B2S
open FiniteNativePatchFamily (compact_parameter_open_tube)

variable {L : Type} [TopologicalSpace L] [ChartedSpace E4 L]

/-- Clear a compact source tile in one actual chart, retaining every supplied
compact-open constraint on the current map. -/
theorem exists_manifold_curve_clear_tile
    (D : DiskInput L) (f : ℂ → L) (hf : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,E4) ∞ f)
    (e : PartialDiffeomorph 𝓘(ℝ,E4) 𝓘(ℝ,E4) L E4 ∞)
    (K U : Set ℂ) (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U)
    (hChart : MapsTo f K e.source) (hV : MapsTo f K D.V)
    (ι : Type) [Fintype ι] (B : ι → Set ℂ) (O : ι → Set L)
    (hB : ∀ j, IsCompact (B j)) (hO : ∀ j, IsOpen (O j))
    (hBO : ∀ j, MapsTo f (B j) (O j)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (g : ℂ → L) (χ : ℂ → ℝ) (v : E4),
      ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,E4) ∞ g ∧ ContDiff ℝ ∞ χ ∧
      (∀ z, χ z ∈ Icc 0 1) ∧ (∀ᶠ z in 𝓝ˢ K, χ z = 1) ∧
      IsCompact (tsupport χ) ∧ tsupport χ ⊆ U ∩ f ⁻¹' e.source ∧
      ‖v‖ < ε ∧ g = e.patchMap f (fun z => e (f z) + χ z • v) ∧
      (∀ z ∈ tsupport χ,
        e (f z) + χ z • v ∈ e.target ∧ g z = e.symm (e (f z) + χ z • v)) ∧
      (∀ z ∉ tsupport χ, g =ᶠ[𝓝 z] f) ∧ MapsTo g K (D.V \ D.A) ∧
      ∀ j, MapsTo g (B j) (O j) := by
  have hAllowed : IsOpen (U ∩ f ⁻¹' e.source) := hU.inter (e.open_source.preimage hf.continuous)
  obtain ⟨s,hs,hsAllowed⟩ := hK.exists_cthickening_subset_open hAllowed
    (fun z hz => ⟨hKU hz,hChart hz⟩)
  have hKint : K ⊆ interior (cthickening s K) :=
    (self_subset_thickening hs K).trans (thickening_subset_interior_cthickening s K)
  obtain ⟨χ,hOne,hZero,hRange⟩ :=
    exists_contMDiffMap_one_nhds_of_subset_interior (I := 𝓘(ℝ,ℂ)) (n := ⊤)
      hK.isClosed hKint
  let ρ : ℂ → ℝ := χ
  have hρ : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ) ∞ ρ := χ.contMDiff
  have hSupp : tsupport ρ ⊆ cthickening s K :=
    closure_minimal (support_subset_iff'.mpr hZero) isClosed_cthickening
  have hCompact : IsCompact (tsupport ρ) :=
    hK.cthickening.of_isClosed_subset (isClosed_tsupport _) hSupp
  have hAllowedSupp : tsupport ρ ⊆ U ∩ f ⁻¹' e.source := hSupp.trans hsAllowed
  have hρBound (z : ℂ) : ‖ρ z‖ ≤ 1 := by
    rw [Real.norm_of_nonneg (hRange z).1]
    exact (hRange z).2
  let family (v : E4) : ℂ → L := e.patchMap f (fun z => e (f z) - ρ z • v)
  obtain ⟨δ,hδ,hJoint,hTarget,hFixed,hZeroMove,_⟩ :=
    e.exists_pos_contMDiffOn_patchMap_bump (S := univ)
      hf.contMDiffOn hρ.contMDiffOn
      (by simpa only [univ_inter] using hCompact)
      (fun _ hz => (hAllowedSupp hz.2).2) hρBound
  have hContinuity (z : ℂ) : ContinuousAt (uncurry family) (0,z) :=
    (hJoint.contMDiffAt ((isOpen_ball.prod isOpen_univ).mem_nhds
      ⟨mem_ball_self hδ,mem_univ _⟩)).continuousAt
  have hKeep (Q : Set ℂ) (W : Set L) (hQ : IsCompact Q) (hW : IsOpen W)
      (hQW : MapsTo f Q W) : ∀ᶠ v in 𝓝 (0 : E4), MapsTo (family v) Q W := by
    obtain ⟨P,hP,hP0,hPkeep⟩ := compact_parameter_open_tube (uncurry family) Q hQ W hW
      (fun z _ => hContinuity z) (fun z hz => by
        change family 0 z ∈ W
        rw [show family 0 z = f z from hZeroMove z]
        exact hQW hz)
    exact Filter.mem_of_superset (hP.mem_nhds hP0) (fun v hv => hPkeep v hv)
  have hAll : ∀ᶠ v in 𝓝 (0 : E4),
      MapsTo (family v) K D.V ∧ ∀ j, MapsTo (family v) (B j) (O j) :=
    (hKeep K D.V hK D.open_V hV).and (Filter.eventually_all.mpr
      (fun j => hKeep (B j) (O j) (hB j) (hO j) (hBO j)))
  obtain ⟨a,ha,hAllBall⟩ := Metric.eventually_nhds_iff.mp hAll
  obtain ⟨c,hc,hCover⟩ := D.curve_cover
  obtain ⟨w,hw,hAvoid⟩ := exists_small_chart_curve_avoiding_vector e f c hf hc
    (lt_min hε (lt_min hδ ha))
  have hwδ : ‖w‖ < δ := hw.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hwa : w ∈ ball (0 : E4) a :=
    mem_ball_zero_iff.mpr (hw.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
  obtain ⟨hwK,hwBO⟩ := hAllBall hwa
  have hg : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,E4) ∞ (family w) :=
    contMDiffOn_univ.mp (hJoint.comp (contMDiff_const.prodMk contMDiff_id).contMDiffOn
      (fun _ _ => ⟨mem_ball_zero_iff.mpr hwδ, mem_univ _⟩))
  refine ⟨family w,ρ,-w,hg,hρ.contDiff,hRange,hOne,hCompact,hAllowedSupp,?_,?_,?_,?_,?_,hwBO⟩
  · rw [norm_neg]
    exact hw.trans_le (min_le_left _ _)
  · unfold family
    simp only [smul_neg,sub_eq_add_neg]
  · intro z hz
    have hSource : f z ∈ e.source := (hAllowedSupp hz).2
    rw [smul_neg, ← sub_eq_add_neg]
    exact ⟨hTarget w hwδ z (mem_univ _) hSource, e.patchMap_of_mem f _ hSource⟩
  · intro z hz
    filter_upwards [(isClosed_tsupport ρ).isOpen_compl.mem_nhds hz] with y hy
    exact hFixed w y hy
  · intro z hz
    refine ⟨hwK hz,?_⟩
    intro hHit
    obtain ⟨i,hi⟩ := mem_iUnion.mp (hCover ⟨hHit,hwK hz⟩)
    obtain ⟨t,ht⟩ := hi
    have hOld := hChart hz
    have hNew := hTarget w hwδ z (mem_univ _) hOld
    have hRangeChart : family w z ∈ e.source := e.patchMap_mem_source _ _ hOld hNew
    have hCoord : e (family w z) = e (f z) - ρ z • w := e.apply_patchMap _ _ hOld hNew
    have hCurve : c i t ∈ e.source := by rw [ht]; exact hRangeChart
    apply hAvoid i z t hOld hCurve
    rw [ht,hCoord,show ρ z = 1 from hOne.self_of_nhdsSet z hz,one_smul,sub_sub_cancel]

end Poincare4D.B2S
