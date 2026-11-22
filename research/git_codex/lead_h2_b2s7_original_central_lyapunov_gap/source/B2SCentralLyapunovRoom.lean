import B2SCentralLyapunovRates
noncomputable section
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.B2S

open ProperCobordism Section10Skeleton NativeComparisonTransport ProperMorseHandleCharts
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.GradientLikeStrip NativeRelativeCriticalSwap UpperTransverse

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

private local instance fiveIsManifold : IsManifold fiveModel ∞ (W U) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance

variable {Z : RelTriad U} {D : BoundaryData Z} {S : MorseState D}
  {C : NativePair S} {X : OneCrossing C} {B : OriginalCommonRegularTube X}

namespace OriginalCommonRegularTube

variable (B)

/-- The accepted original plaque span gives the transported span demanded
by the gap supplier, through the proved positive diagonal read factors. -/
theorem actual_transportedKernelSpan {x : W U} (hx : x ∈ B.domain) (hγ : x ∈ range X.gamma) :
    transportedKernelSpan B x := by
  have hs := B.actual_mixed_kernel_span_at_height (B.height_mem hx)
  rw [← B.actual_orbit_point_eq_plaque_center hx hγ] at hs
  have hscale := B.mixed_scales_pos hx
  intro v hv
  obtain ⟨l,hl,r,hr,hL,hR,he⟩ := hs v hv
  refine ⟨l,hl,r,hr,?_,?_,he⟩
  · have hi := congrArg Prod.fst (B.mixed_deriv_on_oldHeightKernel hx hγ l hl)
    exact (smul_eq_zero.mp (hi.symm.trans hL)).resolve_left hscale.1.ne'
  · have hi := congrArg Prod.snd (B.mixed_deriv_on_oldHeightKernel hx hγ r hr)
    exact (smul_eq_zero.mp (hi.symm.trans hR)).resolve_left hscale.2.ne'

end OriginalCommonRegularTube

variable {A : OriginalCommonBlendCutoffs B} (R : OriginalCommonCalibratedPatch A)

private theorem axial_margin_on_switch_center (R : OriginalCommonCalibratedPatch A) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ commonCenter B '' Icc A.lo A.hi,
      dfV fiveModel A.centralAxial C.strip.V x < -δ := by
  let K := commonCenter B '' Icc A.lo A.hi
  have hK : IsCompact K := isCompact_Icc.image (commonCenter_continuous B)
  have hKR : K ⊆ R.room := R.shorter_center_in_room
  have hN : K.Nonempty := (nonempty_Icc.mpr A.order.2.2.1.le).image _
  obtain ⟨x,hx,hmax⟩ := hK.exists_isMaxOn hN (R.centralAxial_rate_continuous.mono hKR)
  have hγ : x ∈ range X.gamma := by
    obtain ⟨s,_,rfl⟩ := hx
    exact commonCenter_on_orbit B s
  have hneg := R.axial_blend_neg_on_crossing (hKR hx) hγ
  refine ⟨-(dfV fiveModel A.centralAxial C.strip.V x) / 2, by linarith, ?_⟩
  intro y hy
  exact (hmax hy).trans_lt (by linarith)

omit [T2Space P] in
/-- Enlarge the exact switch interval a little within the open good
region, retaining the original height and the calibrated patch bounds. -/
private theorem enlarge_switch_band {G : Set (W U)} (hG : IsOpen G)
    (hK : commonCenter B '' Icc A.lo A.hi ⊆ G) :
    ∃ l r : ℝ, R.l < l ∧ l < A.lo ∧ A.hi < r ∧ r < R.r ∧
      commonCenter B '' Icc l r ⊆ G := by
  let J := (commonCenter B) ⁻¹' G ∩ Ioo R.l R.r
  have hJ : IsOpen J := (hG.preimage (commonCenter_continuous B)).inter isOpen_Ioo
  have hIJ : Icc A.lo A.hi ⊆ J := fun s hs =>
    ⟨hK (mem_image_of_mem _ hs),R.order.2.1.trans_le hs.1,hs.2.trans_lt R.order.2.2.1⟩
  obtain ⟨a,b,⟨ha,hb⟩,hab⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (hJ.mem_nhds (hIJ (left_mem_Icc.mpr A.order.2.2.1.le)))
  obtain ⟨c,d,⟨hc,hd⟩,hcd⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (hJ.mem_nhds (hIJ (right_mem_Icc.mpr A.order.2.2.1.le)))
  let l := (a + A.lo) / 2
  let r := (d + A.hi) / 2
  have hal : a < l := by dsimp [l]; linarith
  have hlo : l < A.lo := by dsimp [l]; linarith
  have hhi : A.hi < r := by dsimp [r]; linarith
  have hrd : r < d := by dsimp [r]; linarith
  have hlj : l ∈ J := hab ⟨hal,hlo.trans hb⟩
  have hrj : r ∈ J := hcd ⟨hc.trans hhi,hrd⟩
  refine ⟨l,r,hlj.2.1,hlo,hhi,hrj.2.2,?_⟩
  rintro _ ⟨s,hs,rfl⟩
  have hsJ : s ∈ J := by
    by_cases h : s < A.lo
    · exact hab ⟨hal.trans_le hs.1,h.trans hb⟩
    by_cases h' : A.hi < s
    · exact hcd ⟨hc.trans h',hs.2.trans_lt hrd⟩
    exact hIJ ⟨le_of_not_gt h,le_of_not_gt h'⟩
  exact hsJ.1

/-- The original switch has a common smaller calibrated patch with
both rates and one compactly contained section neighborhood. -/
theorem exists_originalCentralLyapunovPatch :
    Nonempty (OriginalCentralLyapunovPatch R) := by
  have hband : Icc A.lo A.hi ⊆ Ioo B.cp B.cq := fun s hs =>
    ⟨(A.order.1.trans A.order.2.1).trans_le hs.1,
      hs.2.trans_lt (A.order.2.2.2.1.trans A.order.2.2.2.2)⟩
  obtain ⟨O,_,_,η₀,hO,_,hK,_,_,_,_,_,_,hη₀,_,hgap⟩ :=
    exists_uniform_common_potential_gap B hband
      (fun s hs => B.actual_transportedKernelSpan (B.center s (hband hs)) (commonCenter_on_orbit B s))
  obtain ⟨δ,hδ,hax⟩ := axial_margin_on_switch_center R
  let F := dfV fiveModel A.centralAxial C.strip.V
  let G := O ∩ (R.room ∩ F ⁻¹' Iio (-δ))
  have hG : IsOpen G :=
    hO.inter (R.centralAxial_rate_continuous.isOpen_inter_preimage R.open_room isOpen_Iio)
  have hKG : commonCenter B '' Icc A.lo A.hi ⊆ G := fun _ hx =>
    ⟨hK hx,R.shorter_center_in_room hx,hax _ hx⟩
  obtain ⟨l,r,hl,hlo,hhi,hr,hcov⟩ := enlarge_switch_band R hG hKG
  obtain ⟨N,hN,hn,_,_,hsw⟩ := exists_uniform_flow_patch B hG hcov
  let x₀ := X.gamma B.lower.sectionData.τ
  let : LocallyCompactSpace (ModelProd Euclidean4 (EuclideanHalfSpace 1)) :=
    nativeModel.locallyCompactSpace
  let : LocallyCompactSpace (W U) :=
    ChartedSpace.locallyCompactSpace (ModelProd Euclidean4 (EuclideanHalfSpace 1)) (W U)
  have h₀ : ({x₀} : Set (W U)) ⊆ N ∩ R.V := singleton_subset_iff.mpr ⟨hn,R.anchor_mem⟩
  obtain ⟨V,hV,hxV,hcl,hcomp⟩ :=
    exists_open_between_and_isCompact_closure isCompact_singleton (hN.inter R.open_V) h₀
  have hstay (y : W U) (hy : y ∈ closure V) (s : ℝ) (hs : s ∈ Icc l r) :
      commonRegularMove C B.cp s y ∈ G := hsw y (subset_closure (hcl hy).1) s hs
  have hsub : calibratedSubTube B l r V ⊆ G := by
    intro x hx
    have h := hstay (C.flow.π B.cp x) (subset_closure hx.2.2) (S.f x) (Ioo_subset_Icc_self hx.2.1)
    rwa [B.inverse_p x hx.1] at h
  refine ⟨⟨l,r,⟨hl,hlo,hhi,hr⟩,V,hV,hxV (mem_singleton x₀),hcomp,fun _ hy => (hcl hy).2,
    fun y hy s hs => (hstay y hy s hs).2.1,fun _ hx => (hsub hx).2.1,η₀,hη₀,δ,hδ,?_,?_⟩⟩
  · intro x hx
    exact (show F x < -δ from (hsub hx).2.2).le
  · intro η hη x hx
    exact (hgap η hη x (hsub hx).1).1

end Poincare4D.B2S
