import H1I3OriginalSmoothAttachingCircle
import Mathlib.Analysis.Normed.Module.HahnBanach

noncomputable section
set_option linter.unusedSectionVars false
open Set Function Filter Metric Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.H1.Handle.I3AttachingAnnulus
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport DifferentialGeometry.Manifold
open I3Middle I3StrictLower I3SmoothMiddle I3NativePeriodic I3UpperSide I3AttachingCircle
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} {s : Side} {p q : W U}
  {G : Set (W U)}

def tipStripDomain (C : NativeTipBox U s p G) : Set (ℝ × ℝ) :=
  Icc (-1/8) (1/8) ×ˢ Icc 0 (C.depth/4)

def tipFlatDepth (C : NativeTipBox U s p G) (first : Bool) (x : ℝ) : ℝ :=
  C.depth/2*Real.smoothTransition (tipSigned first x)

def tipStripCoord (C : NativeTipBox U s p G) (v : Euclidean4) (first : Bool) (z : ℝ × ℝ) :
    Euclidean4 × ℝ :=
  (C.center+z.1 • v,tipFlatDepth C first z.1+z.2)

/-- A smooth strip in the very same native box used by the signed germ.
The new coordinate is actual inward depth. -/
def tipStrip (C : NativeTipBox U s p G) (v : Euclidean4) (first : Bool)
    (z : ℝ × ℝ) : W U :=
  C.write (tipStripCoord C v first z)

theorem tipStripCoord_inner (C : NativeTipBox U s p G) {v : Euclidean4}
    (hv : ‖v‖ = C.radius/2) (first : Bool) {z : ℝ × ℝ} (hz : z ∈ tipStripDomain C) :
    tipStripCoord C v first z ∈ ball C.center C.radius ×ˢ Ico 0 C.depth := by
  have hx : |z.1| < 2 := abs_lt.mpr
    ⟨by linarith [hz.1.1],by linarith [hz.1.2]⟩
  have h₀ : 0 ≤ tipFlatDepth C first z.1 := mul_nonneg (by linarith [C.depth_pos])
    (Real.smoothTransition.nonneg _)
  have h₁ : tipFlatDepth C first z.1 ≤ C.depth/2 := by
    unfold tipFlatDepth
    exact (mul_le_mul_of_nonneg_left (Real.smoothTransition.le_one _)
      (by linarith [C.depth_pos])).trans (by simp)
  exact ⟨(tipCoord_mem_inner C hv first hx).1,add_nonneg h₀ hz.2.1,
    by change tipFlatDepth C first z.1+z.2 < C.depth
       linarith [hz.2.2,C.depth_pos]⟩

theorem tipStripCoord_mem (C : NativeTipBox U s p G) {v : Euclidean4}
    (hv : ‖v‖ = C.radius/2) (first : Bool) {z : ℝ × ℝ} (hz : z ∈ tipStripDomain C) :
    tipStripCoord C v first z ∈ closedBall C.center C.radius ×ˢ Icc 0 C.depth := by
  have h := tipStripCoord_inner C hv first hz
  exact ⟨ball_subset_closedBall h.1,h.2.1,h.2.2.le⟩

theorem tipStrip_read (C : NativeTipBox U s p G) {v : Euclidean4}
    (hv : ‖v‖ = C.radius/2) (first : Bool) {z : ℝ × ℝ} (hz : z ∈ tipStripDomain C) :
    C.read (tipStrip C v first z) = tipStripCoord C v first z :=
  C.read_write _ (tipStripCoord_mem C hv first hz)

theorem tipStrip_depth (C : NativeTipBox U s p G) {v : Euclidean4}
    (hv : ‖v‖ = C.radius/2) (first : Bool) {z : ℝ × ℝ} (hz : z ∈ tipStripDomain C) :
    sideDepth U s (tipStrip C v first z) = tipFlatDepth C first z.1+z.2 :=
  (C.read_depth _).symm.trans (congrArg Prod.snd (tipStrip_read C hv first hz))

theorem tipStrip_mapsTo (C : NativeTipBox U s p G) {v : Euclidean4}
    (hv : ‖v‖ = C.radius/2) (first : Bool) :
    MapsTo (tipStrip C v first) (tipStripDomain C) (C.region ∩ G) :=
  fun _ hz => ⟨C.map_inner (tipStripCoord_inner C hv first hz),
    C.map_write (tipStripCoord_mem C hv first hz)⟩

theorem tipStrip_interior (C : NativeTipBox U s p G) {v : Euclidean4}
    (hv : ‖v‖ = C.radius/2) (first : Bool) {z : ℝ × ℝ}
    (hz : z ∈ tipStripDomain C) (hr : 0 < z.2) : tipStrip C v first z ∈ interiorStratum U := by
  have h := tipStripCoord_inner C hv first hz
  apply sideDepth_physical_interior s
  · rw [tipStrip_depth C hv first hz]
    exact add_pos_of_nonneg_of_pos
      (mul_nonneg (by linarith [C.depth_pos]) (Real.smoothTransition.nonneg _)) hr
  · rw [tipStrip_depth C hv first hz]
    exact h.2.2.trans C.depth_small

theorem tipStrip_base (C : NativeTipBox U s p G) (v : Euclidean4) (first : Bool) (x : ℝ) :
    tipStrip C v first (x,0) = tipGerm C v first x := by
  simp [tipStrip,tipStripCoord,tipFlatDepth,tipGerm,tipCoord]

theorem tipFlatDepth_smooth (C : NativeTipBox U s p G) (first : Bool) :
    ContDiff ℝ ∞ (tipFlatDepth C first) := by
  exact contDiff_const.mul ((Real.smoothTransition.contDiff (n := ⊤)).comp (tipSigned_smooth first))

theorem tipStrip_smooth (C : NativeTipBox U s p G) {v : Euclidean4}
    (hv : ‖v‖ = C.radius/2) (first : Bool) :
    ContMDiffOn 𝓘(ℝ,ℝ × ℝ) nativeModel ∞ (tipStrip C v first) (tipStripDomain C) := by
  have h₁ : ContDiff ℝ ∞ (fun z : ℝ × ℝ => C.center+z.1 • v) :=
    contDiff_const.add (contDiff_fst.smul contDiff_const)
  have h₂ : ContDiff ℝ ∞ (fun z : ℝ × ℝ => tipFlatDepth C first z.1+z.2) :=
    ((tipFlatDepth_smooth C first).comp contDiff_fst).add contDiff_snd
  have h : ContMDiff 𝓘(ℝ,ℝ × ℝ) (𝓘(ℝ,Euclidean4).prod 𝓘(ℝ)) ∞ (tipStripCoord C v first) :=
    h₁.contMDiff.prodMk h₂.contMDiff
  exact C.smooth_write.comp h.contMDiffOn (fun _ hz => tipStripCoord_mem C hv first hz)

theorem tipStripDomain_uniqueMDiff (C : NativeTipBox U s p G) :
    UniqueMDiffOn 𝓘(ℝ,ℝ × ℝ) (tipStripDomain C) :=
  ((uniqueDiffOn_Icc (by norm_num : (-1/8:ℝ) < 1/8)).prod
    (uniqueDiffOn_Icc (by linarith [C.depth_pos] : (0:ℝ) < C.depth/4))).uniqueMDiffOn

theorem tipStrip_left_inverse (C : NativeTipBox U s p G) {v : Euclidean4}
    (hv : ‖v‖ = C.radius/2) (first : Bool) :
    ∃ g : W U → ℝ × ℝ,
      ContMDiffOn nativeModel 𝓘(ℝ,ℝ × ℝ) ∞ g C.region ∧
      EqOn (g ∘ tipStrip C v first) id (tipStripDomain C) := by
  have hn : ‖v‖ ≠ 0 := by linarith [C.radius_pos]
  obtain ⟨d,_,hd⟩ := exists_dual_vector ℝ v hn
  let l : Euclidean4 →L[ℝ] ℝ := ‖v‖⁻¹ • d
  have hl : l v = 1 := by
    change ‖v‖⁻¹ * d v = 1
    rw [hd]
    simpa only [RCLike.ofReal_real_eq_id,id_eq] using inv_mul_cancel₀ hn
  let x : W U → ℝ := fun w => l ((C.read w).1-C.center)
  have hx : ContMDiffOn nativeModel 𝓘(ℝ) ∞ x C.region :=
    l.contDiff.contMDiff.comp_contMDiffOn (C.smooth_base.sub contMDiffOn_const)
  let g : W U → ℝ × ℝ := fun w => (x w,sideDepth U s w-tipFlatDepth C first (x w))
  have hr := (sideDepth_smooth U s).contMDiffOn.sub
    ((tipFlatDepth_smooth C first).contMDiff.comp_contMDiffOn hx)
  refine ⟨g,?_,?_⟩
  · exact (contMDiffOn_prod_module_iff g).mpr ⟨hx,hr⟩
  · intro z hz
    have he : x (tipStrip C v first z) = z.1 := by
      change l ((C.read (tipStrip C v first z)).1-C.center) = z.1
      rw [tipStrip_read C hv first hz]
      change l (C.center+z.1 • v-C.center) = z.1
      rw [add_sub_cancel_left,map_smul,hl,smul_eq_mul,mul_one]
    change (x (tipStrip C v first z),sideDepth U s (tipStrip C v first z)-
      tipFlatDepth C first (x (tipStrip C v first z))) = z
    rw [he,tipStrip_depth C hv first hz,add_sub_cancel_left]

theorem tipStrip_rank (C : NativeTipBox U s p G) {v : Euclidean4}
    (hv : ‖v‖ = C.radius/2) (first : Bool) {z : ℝ × ℝ} (hz : z ∈ tipStripDomain C) :
    Injective (mfderivWithin 𝓘(ℝ,ℝ × ℝ) nativeModel (tipStrip C v first) (tipStripDomain C) z) := by
  obtain ⟨g,hg,he⟩ := tipStrip_left_inverse C hv first
  have hgz := hg.contMDiffAt (C.open_region.mem_nhds (tipStrip_mapsTo C hv first hz).1)
  have hx := tipStripDomain_uniqueMDiff C z hz
  have hc := mfderiv_comp_mfderivWithin z (hgz.mdifferentiableAt (by simp))
    ((tipStrip_smooth C hv first).mdifferentiableOn (by simp) z hz) hx
  rw [mfderivWithin_congr_of_mem he hz,mfderivWithin_id hx] at hc
  have hleft : LeftInverse (mfderiv nativeModel 𝓘(ℝ,ℝ × ℝ) g (tipStrip C v first z))
      (mfderivWithin 𝓘(ℝ,ℝ × ℝ) nativeModel (tipStrip C v first) (tipStripDomain C) z) :=
    fun v => (congrArg (fun d => d v) hc).symm
  exact hleft.injective

theorem tipStrip_embedding (C : NativeTipBox U s p G) {v : Euclidean4}
    (hv : ‖v‖ = C.radius/2) (first : Bool) :
    IsEmbedding (fun z : tipStripDomain C => tipStrip C v first z.val) := by
  obtain ⟨g,_,he⟩ := tipStrip_left_inverse C hv first
  have hC : IsCompact (tipStripDomain C) := isCompact_Icc.prod isCompact_Icc
  let _ : CompactSpace (tipStripDomain C) := isCompact_iff_compactSpace.mp hC
  apply Continuous.isClosedEmbedding _ _ |>.isEmbedding
  · exact continuousOn_iff_continuous_domRestrict.mp (tipStrip_smooth C hv first).continuousOn
  · intro x y hx
    exact Subtype.ext ((he x.property).symm.trans ((congrArg g hx).trans (he y.property)))

end Poincare4D.H1.Handle.I3AttachingAnnulus
