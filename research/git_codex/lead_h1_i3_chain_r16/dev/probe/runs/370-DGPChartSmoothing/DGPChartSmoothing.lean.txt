import DGPBasic
import Mathlib.Geometry.Manifold.SmoothApprox
import Mathlib.Geometry.Manifold.PartitionOfUnity

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Filter Metric Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap

namespace Poincare4D.H1.Handle.DGP
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport DifferentialGeometry.Topology.Manifold
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}

abbrev nativeCoords := Euclidean4 × Disk 1
abbrev SmoothAtDisk (f : ℂ → W U) (x : ℂ) :=
  ContMDiffWithinAt 𝓘(ℝ,ℂ) nativeModel ∞ f (closedBall 0 1) x

theorem smooth_cutoff_for_compact {K O : Set ℂ} (hK : IsCompact K) (hO : IsOpen O) (hKO : K ⊆ O) :
    ∃ χ : ℂ → ℝ, ContDiff ℝ ∞ χ ∧ (∀ x, χ x ∈ Icc 0 1) ∧
      IsCompact (tsupport χ) ∧ tsupport χ ⊆ O ∧ K ⊆ interior {x | χ x = 1} := by
  obtain ⟨S,hS,hKS,hSO,hSc⟩ := exists_open_between_and_isCompact_closure hK hO hKO
  obtain ⟨T,hT,hST,hTO,hTc⟩ := exists_open_between_and_isCompact_closure hSc hO hSO
  obtain ⟨χ,hχ,hRange,hSupp,hOne⟩ :=
    exists_contDiff_support_eq_eq_one_iff hT isClosed_closure hST (n := (⊤ : ℕ∞))
  have hTs : tsupport χ = closure T := by rw [tsupport,hSupp]
  refine ⟨χ,hχ,fun x => hRange (mem_range_self x),hTs ▸ hTc,hTs ▸ hTO,?_⟩
  exact hKS.trans (interior_maximal (fun x hx => (hOne x).mp (subset_closure hx)) hS)

private theorem extend_chart_coordinates {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {O K : Set ℂ} (hO : IsOpen O) (hK : IsCompact K) (hKO : K ⊆ O)
    (c : ℂ → F) (hc : ContinuousOn c O) :
    ∃ f : ℂ → F, Continuous f ∧ EqOn f c K := by
  obtain ⟨θ,hθ,_,_,hθO,hθK⟩ := smooth_cutoff_for_compact hK hO hKO
  refine ⟨fun z => θ z • c z,continuous_iff_continuousAt.mpr ?_,?_⟩
  · intro z
    by_cases hz : z ∈ O
    · exact hθ.continuous.continuousAt.smul ((hc z hz).continuousAt (hO.mem_nhds hz))
    · have hzT : z ∉ tsupport θ := fun h => hz (hθO h)
      apply continuousAt_const.congr_of_eventuallyEq
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hzT] with w hw
      rw [notMem_support.mp (fun h => hw (subset_closure h)),zero_smul]
  · intro z hz
    change θ z • c z = c z
    rw [show θ z = 1 from (show z ∈ {x | θ x = 1} from interior_subset (hθK hz)),one_smul]

private theorem graph_buffer {F : Type} [NormedAddCommGroup F] {K : Set ℂ}
    (hK : IsCompact K) {c : ℂ → F} (hc : ContinuousOn c K)
    {Q : Set (ℂ × F)} (hQ : IsOpen Q) (hMap : ∀ z ∈ K, (z,c z) ∈ Q) :
    ∃ ε > 0, ∀ z ∈ K, ∀ y, dist y (c z) < ε → (z,y) ∈ Q := by
  let a (z : ℂ) := (z,c z)
  have ha : IsCompact (a '' K) := hK.image_of_continuousOn (continuousOn_id.prodMk hc)
  obtain ⟨ε,hε,hεQ⟩ := ha.exists_thickening_subset_open hQ (image_subset_iff.mpr hMap)
  refine ⟨ε,hε,fun z hz y hy => hεQ ?_⟩
  rw [thickening_eq_biUnion_ball]
  exact mem_iUnion₂.mpr ⟨a z,mem_image_of_mem a hz,by simp [mem_ball,Prod.dist_eq,a,hy]⟩

/-- Smooth a compact part of a disk in one chart and keep every region that
was already smooth. An arbitrary open graph condition controls the same
phase, allowing subsequent charts to stay available. -/
theorem smooth_disk_in_chart
    (d : PartialDiffeomorph nativeModel 𝓘(ℝ,nativeCoords) (W U) nativeCoords ∞)
    (f : ℂ → W U) (hf : ContinuousOn f (closedBall 0 1))
    {K O : Set ℂ} (hK : IsCompact K) (hO : IsOpen O) (hKO : K ⊆ O)
    (hOdisk : O ⊆ ball 0 1) (hChart : MapsTo f O d.source)
    (Q : Set (ℂ × W U)) (hQ : IsOpen Q) (hQf : ∀ z ∈ ball (0 : ℂ) 1, (z,f z) ∈ Q) :
    ∃ (g : ℂ → W U) (H : C(unitInterval × DiskDomain ℂ,W U)),
      ContinuousOn g (closedBall 0 1) ∧
      (∀ z ∈ K, SmoothAtDisk g z) ∧ (∀ z ∈ closedBall 0 1, SmoothAtDisk f z → SmoothAtDisk g z) ∧
      (∀ t (z : DiskDomain ℂ), z.val ∉ O → H (t,z) = f z.val) ∧
      (∀ z : DiskDomain ℂ, H (0,z) = f z.val) ∧
      (∀ z : DiskDomain ℂ, H (1,z) = g z.val) ∧
      ∀ t (z : DiskDomain ℂ), z.val ∈ ball 0 1 → (z.val,H (t,z)) ∈ Q := by
  classical
  obtain ⟨χ,hχ,hχI,hχcomp,hχO,hχK⟩ := smooth_cutoff_for_compact hK hO hKO
  let c := d ∘ f
  have hc : ContinuousOn c O :=
    d.contMDiffOn.continuousOn.comp
      (hf.mono (hOdisk.trans ball_subset_closedBall)) hChart
  obtain ⟨a,ha,hac⟩ := extend_chart_coordinates hO hχcomp hχO c hc
  let R : Set (ℂ × nativeCoords) :=
    (univ ×ˢ d.target) ∩ (fun y => (y.1,d.symm y.2)) ⁻¹' Q
  have hR : IsOpen R :=
    (continuousOn_fst.prodMk (d.symm.contMDiffOn.continuousOn.comp continuous_snd.continuousOn
      (fun _ h => h.2))).isOpen_inter_preimage (isOpen_univ.prod d.open_target) hQ
  have hR₀ (z : ℂ) (hz : z ∈ O) : (z,c z) ∈ R := by
    refine ⟨⟨mem_univ _,d.map_source (hChart hz)⟩,?_⟩
    change (z,d.symm (d (f z))) ∈ Q
    have he : d.symm (d (f z)) = f z := d.left_inv (hChart hz)
    rw [he]
    exact hQf z (hOdisk hz)
  obtain ⟨ε,hε,hεR⟩ := graph_buffer hχcomp (hc.mono hχO) hR (fun z hz => hR₀ z (hχO hz))
  obtain ⟨b,hb,hba,_⟩ := ha.exists_contDiff_approx ⊤ (ε := fun _ => ε) continuous_const (fun _ => hε)
  let path (t : unitInterval) (z : ℂ) : nativeCoords := c z + ((t:ℝ) * χ z) • (b z - c z)
  have hPath (t : unitInterval) (z : ℂ) (hz : z ∈ O) : (z,path t z) ∈ R := by
    by_cases hs : z ∈ tsupport χ
    · apply hεR z hs
      have hba' := hba z
      rw [hac hs, dist_eq_norm] at hba'
      rw [dist_eq_norm,show path t z - c z = ((t:ℝ) * χ z) • (b z-c z) from by
        unfold path; abel,norm_smul,Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg t.property.1 (hχI z).1)]
      exact (mul_le_of_le_one_left (norm_nonneg _) (mul_le_one₀ t.property.2 (hχI z).1 (hχI z).2)).trans_lt hba'
    · have hz0 : χ z = 0 := notMem_support.mp (fun h => hs (subset_closure h))
      have he : path t z = c z := by simp [path,hz0]
      rw [he]
      exact hR₀ z hz
  let move (t : unitInterval) (z : ℂ) := if z ∈ O then d.symm (path t z) else f z
  have hFix (t : unitInterval) (z : ℂ) (hz : z ∉ tsupport χ) : move t z = f z := by
    by_cases hzO : z ∈ O
    · have hz0 : χ z = 0 := notMem_support.mp (fun h => hz (subset_closure h))
      have he : path t z = c z := by simp [path,hz0]
      change (if z ∈ O then d.symm (path t z) else f z) = _
      rw [ite_eq_left hzO,he]
      exact d.left_inv (hChart hzO)
    · exact ite_eq_right hzO
  have hMoveC : Continuous (fun q : unitInterval × DiskDomain ℂ => move q.1 q.2.val) := by
    let π (q : unitInterval × DiskDomain ℂ) : ℂ := q.2.val
    have hπ : Continuous π := continuous_subtype_val.comp continuous_snd
    have hC : ContinuousOn (c ∘ π) (π ⁻¹' O) := hc.comp hπ.continuousOn (fun _ hx => hx)
    have ht : Continuous (fun q : unitInterval × DiskDomain ℂ => (q.1:ℝ)) :=
      continuous_subtype_val.comp continuous_fst
    have hcPath : ContinuousOn (fun q : unitInterval × DiskDomain ℂ => path q.1 (π q)) (π ⁻¹' O) :=
      hC.add ((ht.continuousOn.mul (hχ.continuous.comp hπ).continuousOn).smul
        ((hb.continuous.comp hπ).continuousOn.sub hC))
    have h₁ : ContinuousOn (fun q : unitInterval × DiskDomain ℂ => move q.1 (π q)) (π ⁻¹' O) :=
      (d.symm.contMDiffOn.continuousOn.comp hcPath (fun q hq => (hPath q.1 (π q) hq).1.2)).congr
        (fun q hq => ite_eq_left hq)
    have h₂ : ContinuousOn (fun q : unitInterval × DiskDomain ℂ => move q.1 (π q))
        (π ⁻¹' (tsupport χ)ᶜ) :=
      ((continuousOn_iff_continuous_domRestrict.mp hf).comp continuous_snd).continuousOn.congr
        (fun q hq => hFix q.1 (π q) hq)
    refine continuous_iff_continuousAt.mpr fun q => ?_
    by_cases hq : π q ∈ O
    · exact (h₁ q hq).continuousAt ((hO.preimage hπ).mem_nhds hq)
    · have hqt : π q ∉ tsupport χ := fun h => hq (hχO h)
      exact (h₂ q hqt).continuousAt ((isClosed_closure.isOpen_compl.preimage hπ).mem_nhds hqt)
  let g := move 1
  have hgAt (z : ℂ) (hz : z ∈ O) (hs : ContMDiffAt 𝓘(ℝ,ℂ) 𝓘(ℝ,nativeCoords) ∞ (path 1) z) :
      SmoothAtDisk g z := by
    have hTarget := (hPath 1 z hz).1.2
    have hG := ((d.symm.contMDiffOn _ hTarget).contMDiffAt (d.open_target.mem_nhds hTarget)).comp z hs
    exact (hG.congr_of_eventuallyEq (by
      filter_upwards [hO.mem_nhds hz] with w hw
      exact ite_eq_left hw)).contMDiffWithinAt
  refine ⟨g,⟨_,hMoveC⟩,?_,?_,?_,?_,?_,fun _ => rfl,?_⟩
  · apply continuousOn_iff_continuous_domRestrict.mpr
    exact hMoveC.comp (continuous_const.prodMk continuous_id)
  · intro z hz
    have hzO := hKO hz
    have hE : path 1 =ᶠ[𝓝 z] b := by
      filter_upwards [isOpen_interior.mem_nhds (hχK hz)] with w hw
      have hχw : χ w = 1 := (show w ∈ {x | χ x = 1} from interior_subset hw)
      change c w + ((1 : ℝ) * χ w) • (b w - c w) = b w
      rw [hχw,mul_one,one_smul]
      abel
    exact hgAt z hzO (hb.contMDiff.contMDiffAt.congr_of_eventuallyEq hE)
  · intro z hz hfz
    by_cases hzT : z ∈ tsupport χ
    · have hzO := hχO hzT
      have hNP : closedBall (0 : ℂ) 1 ∈ 𝓝 z :=
        mem_of_superset ((@isOpen_ball ℂ _ 0 1).mem_nhds (hOdisk hzO)) ball_subset_closedBall
      have hd := (d.contMDiffOn (f z) (hChart hzO)).contMDiffAt (d.open_source.mem_nhds (hChart hzO))
      have hCAt : ContMDiffAt 𝓘(ℝ,ℂ) 𝓘(ℝ,nativeCoords) ∞ c z := hd.comp z (hfz.contMDiffAt hNP)
      apply hgAt z hzO
      exact hCAt.add ((contMDiffAt_const.mul hχ.contMDiff.contMDiffAt).smul
        (hb.contMDiff.contMDiffAt.sub hCAt))
    · have hE : g =ᶠ[𝓝 z] f := by
        filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hzT] with w hw
        exact hFix 1 w hw
      exact hfz.congr_of_eventuallyEq_of_mem (hE.filter_mono nhdsWithin_le_nhds) hz
  · intro t z hz
    exact ite_eq_right hz
  · intro z
    by_cases hz : z.val ∈ O
    · change move 0 z.val = _
      have he : path 0 z.val = c z.val := by simp [path]
      change (if z.val ∈ O then d.symm (path 0 z.val) else f z.val) = _
      rw [ite_eq_left hz,he]
      exact d.left_inv (hChart hz)
    · exact ite_eq_right hz
  · intro t z hz
    by_cases h : z.val ∈ O
    · change (z.val,move t z.val) ∈ Q
      have he : move t z.val = d.symm (path t z.val) := ite_eq_left h
      rw [he]
      exact (hPath t z.val h).2
    · change (z.val,move t z.val) ∈ Q
      rw [show move t z.val = f z.val from ite_eq_right h]
      exact hQf z.val hz

end Poincare4D.H1.Handle.DGP
