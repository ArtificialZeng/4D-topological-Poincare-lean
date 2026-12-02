import B2SCommonRegularOrbit
noncomputable section
open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff Classical

namespace Poincare4D.B2S

open ProperCobordism Section10Skeleton NativeComparisonTransport ProperMorseHandleCharts
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.GradientLikeStrip
open DifferentialGeometry.Topology.Morse.CellAttachment
open NativeRelativeCriticalSwap LowerModel

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

private local instance fiveIsManifold : IsManifold fiveModel ∞ (W U) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance

variable {Z : RelTriad U} {D : BoundaryData Z} {S : MorseState D} {C : NativePair S}

variable {X : OneCrossing C}

theorem isOpen_commonRegularRoom (C : NativePair S) : IsOpen (commonRegularRoom C) :=
  ((isOpen_interior.sdiff isClosed_closure).inter
    (isOpen_Ioo.preimage S.smooth.continuous)).sdiff C.strip.isClosed_closedSmallBalls

omit [T2Space P] in
private theorem commonMove_continuous (C : NativePair S) (cp : ℝ) :
    Continuous (fun z : ℝ × W U => commonRegularMove C cp z.1 z.2) :=
  (originalFlow_joint_continuous C).comp ((continuous_const.sub continuous_fst).prodMk continuous_snd)

theorem originalMiddle_center (L : OriginalLowerModelTube X) (H : OriginalUpperModelTube X)
    (hclear : closure (range X.gamma) ⊆ originalCancellationRoom D)
    {s : ℝ} (hs : s ∈ Icc L.sectionData.cp H.cq) :
    commonRegularMove C L.sectionData.cp s (X.gamma L.sectionData.τ) ∈ commonRegularRoom C := by
  have hg := originalMiddle_time_gap L H
  have ht : L.sectionData.cp - s + L.sectionData.τ ∈ Icc H.τ L.sectionData.τ :=
    ⟨by linarith [hs.2], by linarith [hs.1]⟩
  unfold commonRegularMove
  rw [← X.orbit]
  exact ⟨⟨hclear (subset_closure (mem_range_self _)),
    original_closedOrbit_strictBand X (subset_closure (mem_range_self _))⟩,
    originalMiddle_avoids L H ht⟩

omit [T2Space P] in
private theorem pPatch_open (L : OriginalLowerModelTube X) :
    IsOpen ((lowerChart C).χ '' lowerModelPatch C L.sectionData.ρ) := by
  let d := lowerChart C
  exact (d.χ.isOpen_image_iff_of_subset_source
    (fun y hy => d.hsrc y (hy.1.le.trans L.sectionData.radius_le))).mpr
    ((isOpen_morseNorm_lt _).inter
      (isOpen_ne_fun (continuous_posPart d.hk) continuous_const))

omit [T2Space P] in
private theorem qPatch_open (H : OriginalUpperModelTube X) :
    IsOpen ((upperNativeChart C).χ '' upperModelPatch C H.ρ) := by
  let d := upperNativeChart C
  exact (d.χ.isOpen_image_iff_of_subset_source
    (fun y hy => d.hsrc y (hy.1.le.trans H.radius_le))).mpr
    ((isOpen_morseNorm_lt _).inter
      (isOpen_ne_fun (continuous_negPart d.hk) continuous_const))

/-- Compactness in the time coordinate gives one uniform neighborhood,
including the actual lower and upper section patches. -/
private theorem exists_commonRegularSectionRoom (L : OriginalLowerModelTube X)
    (H : OriginalUpperModelTube X)
    (hclear : closure (range X.gamma) ⊆ originalCancellationRoom D) :
    ∃ V : Set (W U), IsOpen V ∧ X.gamma L.sectionData.τ ∈ V ∧ IsCompact (closure V) ∧
      (∀ y ∈ closure V, ∀ s ∈ Icc L.sectionData.cp H.cq,
        commonRegularMove C L.sectionData.cp s y ∈ commonRegularRoom C) ∧
      closure V ⊆ (lowerChart C).χ '' lowerModelPatch C L.sectionData.ρ ∧
      MapsTo (commonRegularMove C L.sectionData.cp H.cq) (closure V)
        ((upperNativeChart C).χ '' upperModelPatch C H.ρ) := by
  let B := L.sectionData
  let x := X.gamma B.τ
  let F := fun z : ℝ × W U => commonRegularMove C B.cp z.1 z.2
  have hF : Continuous F := commonMove_continuous C B.cp
  have hG : IsOpen (F ⁻¹' commonRegularRoom C) := (isOpen_commonRegularRoom C).preimage hF
  have hprod : Icc B.cp H.cq ×ˢ ({x} : Set (W U)) ⊆ F ⁻¹' commonRegularRoom C := by
    rintro ⟨s,y⟩ ⟨hs,hy⟩
    obtain rfl := mem_singleton_iff.mp hy
    exact originalMiddle_center L H hclear hs
  obtain ⟨J,N,_,hN,hI,hxN,hJN⟩ := generalized_tube_lemma isCompact_Icc isCompact_singleton hG hprod
  let P₀ := (lowerChart C).χ '' lowerModelPatch C B.ρ
  let Q₀ := (upperNativeChart C).χ '' upperModelPatch C H.ρ
  let N₀ := N ∩ P₀ ∩ (commonRegularMove C B.cp H.cq) ⁻¹' Q₀
  have hU : Continuous (commonRegularMove C B.cp H.cq) :=
    C.flow.continuous_flow (B.cp - H.cq)
  have hN₀ : IsOpen N₀ := (hN.inter (pPatch_open L)).inter ((qPatch_open H).preimage hU)
  have hmove : commonRegularMove C B.cp H.cq x = X.gamma H.τ := by
    unfold commonRegularMove
    rw [← X.orbit, show B.cp - H.cq + B.τ = H.τ by
      have := originalMiddle_time_gap L H
      change B.τ - H.τ = H.cq - B.cp at this
      linarith]
  have hxN₀ : x ∈ N₀ :=
    ⟨⟨hxN (mem_singleton x), B.section_in_chart⟩, by
      change commonRegularMove C B.cp H.cq x ∈ Q₀
      rw [hmove]
      exact H.section_in_chart⟩
  let : LocallyCompactSpace (ModelProd Euclidean4 (EuclideanHalfSpace 1)) :=
    nativeModel.locallyCompactSpace
  let : LocallyCompactSpace (W U) :=
    ChartedSpace.locallyCompactSpace (ModelProd Euclidean4 (EuclideanHalfSpace 1)) (W U)
  obtain ⟨V,hV,hxV,hcl,hcomp⟩ := exists_open_between_and_isCompact_closure
    (isCompact_singleton (x := x)) hN₀ (singleton_subset_iff.mpr hxN₀)
  refine ⟨V,hV,hxV (mem_singleton x),hcomp,?_,fun _ hy => (hcl hy).1.2,fun _ hy => (hcl hy).2⟩
  intro y hy s hs
  change (s,y) ∈ F ⁻¹' commonRegularRoom C
  exact hJN ⟨hI hs,(hcl hy).1.1⟩

omit [T2Space P] in
private theorem move_height_of_stays (L : OriginalLowerModelTube X)
    (H : OriginalUpperModelTube X) {y : W U} (hy : S.f y = L.sectionData.cp)
    (hstay : ∀ s ∈ Icc L.sectionData.cp H.cq,
      commonRegularMove C L.sectionData.cp s y ∈ commonRegularRoom C)
    {s : ℝ} (hs : s ∈ Icc L.sectionData.cp H.cq) :
    S.f (commonRegularMove C L.sectionData.cp s y) = s := by
  let B := L.sectionData
  have ht : B.cp - s ≤ 0 := sub_nonpos.mpr hs.1
  have hv : S.f (C.flow.flow (B.cp - s) y) ∈ Icc C.a C.b :=
    Ioo_subset_Icc_self (hstay s hs).1.2
  have h := C.flow.f_flow_eq_sub_of_avoid_uIcc' (original_height_smooth_five S)
    (hy.symm ▸ Ioo_subset_Icc_self B.cut_mem) hv
    (fun u hu p hp hm => by
      rw [uIcc_of_ge ht] at hu
      have hm' : B.cp - u ∈ Icc B.cp H.cq :=
        ⟨by linarith [hu.2], by linarith [hu.1, hs.2]⟩
      have hh := (hstay (B.cp - u) hm').2
      unfold commonRegularMove at hh
      rw [sub_sub_cancel] at hh
      exact C.strip.notMem_closedSmallBalls_iff.mp hh p hp
        (C.strip.smallBall_subset_closedSmallBall p hp hm))
    (B.cp - s) right_mem_uIcc
  change S.f (C.flow.flow (B.cp - s) y) = s
  rw [h,hy,sub_sub_cancel]

omit [T2Space P] in
private theorem move_project_eq (C : NativePair S) {a c s : ℝ} {y : W U}
    (h : S.f (commonRegularMove C a s y) = s) :
    C.flow.π c (commonRegularMove C a s y) = commonRegularMove C a c y := by
  unfold RelativeGradientFlow.π
  rw [h, commonRegularMove, C.flow.add, show a - s + (s - c) = a - c by ring]
  rfl

omit [T2Space P] in
private theorem move_flow_rebase (C : NativePair S) (a s u : ℝ) (y : W U) :
    C.flow.flow u (commonRegularMove C a s y) = commonRegularMove C a (s - u) y := by
  simp only [commonRegularMove, C.flow.add]
  congr 1
  ring

/-- The two witnessed cuts on one literal crossing determine the actual
common regular tube once the original orbit has closed-collar clearance. -/
theorem originalCommonRegularTube_of_cuts (L : OriginalLowerModelTube X)
    (H : OriginalUpperModelTube X)
    (hclear : closure (range X.gamma) ⊆ originalCancellationRoom D) :
    Nonempty (OriginalCommonRegularTube X) := by
  let B := L.sectionData
  obtain ⟨V,hV,hxV,hcomp,hstay,hpatchP,hpatchQ⟩ := exists_commonRegularSectionRoom L H hclear
  have hheight (y : W U) (hy : y ∈ commonRegularSection C B.cp V)
      (s : ℝ) (hs : s ∈ Icc B.cp H.cq) :
      S.f (commonRegularMove C B.cp s y) = s :=
    move_height_of_stays L H hy.2 (hstay y (subset_closure hy.1)) hs
  have hproj (y : W U) (hy : y ∈ commonRegularSection C B.cp V)
      (s : ℝ) (hs : s ∈ Icc B.cp H.cq) :
      C.flow.π B.cp (commonRegularMove C B.cp s y) = y ∧
      C.flow.π H.cq (commonRegularMove C B.cp s y) = commonRegularMove C B.cp H.cq y := by
    refine ⟨(move_project_eq C (c := B.cp) (hheight y hy s hs)).trans ?_,
      move_project_eq C (hheight y hy s hs)⟩
    simp only [commonRegularMove, sub_self, C.flow.flow_zero]
  have hmem (y : W U) (hy : y ∈ commonRegularSection C B.cp V)
      (s : ℝ) (hs : s ∈ Ioo B.cp H.cq) :
      commonRegularMove C B.cp s y ∈ commonRegularDomain C L H V := by
    let x := commonRegularMove C B.cp s y
    have hS := Ioo_subset_Icc_self hs
    have hxy : S.f x = s := hheight y hy s hS
    have hxR := hstay y (subset_closure hy.1) s hS
    have hregular (c : ℝ) (hc : c ∈ Icc B.cp H.cq) : x ∈ C.flow.regularFlowDomain c := by
      refine ⟨hxR.1.2, fun u hu p hp => ?_⟩
      rw [hxy, mem_uIcc] at hu
      have hu' : s - u ∈ Icc B.cp H.cq := by
        rcases hu with h | h <;> constructor <;> linarith [h.1,h.2,hc.1,hc.2,hs.1,hs.2]
      rw [move_flow_rebase]
      exact C.strip.notMem_closedSmallBalls_iff.mp (hstay y (subset_closure hy.1) _ hu').2 p hp
    have hp := (hproj y hy s hS).1
    have hq := (hproj y hy s hS).2
    have hxlo : B.cp < S.f x := hxy.symm ▸ hs.1
    have hxhi : S.f x < H.cq := hxy.symm ▸ hs.2
    have hP : C.flow.π B.cp x ∈ (lowerChart C).χ '' lowerModelPatch C B.ρ := by
      change C.flow.π B.cp (commonRegularMove C B.cp s y) ∈ _
      rw [hp]
      exact hpatchP (subset_closure hy.1)
    have hQ : C.flow.π H.cq x ∈ (upperNativeChart C).χ '' upperModelPatch C H.ρ := by
      change C.flow.π H.cq (commonRegularMove C B.cp s y) ∈ _
      rw [hq]
      exact hpatchQ (subset_closure hy.1)
    have hV' : C.flow.π B.cp x ∈ V := hp.symm ▸ hy.1
    exact ⟨⟨⟨⟨hxlo,hregular _ (left_mem_Icc.mpr (hs.1.trans hs.2).le)⟩,hP⟩,
      ⟨⟨hxhi,hregular _ (right_mem_Icc.mpr (hs.1.trans hs.2).le)⟩,hQ⟩⟩,hV'⟩
  have hc := originalCommonCut_order L H
  refine ⟨⟨L,H,hc.1,hc.2,originalMiddle_time_gap L H,V,hV,hxV,hcomp,hstay,hheight,?_,
    fun s hs => hmem _ ⟨hxV,B.section_height⟩ s hs,hmem,?_,?_,hproj⟩⟩
  · exact ((isOpen_lowerModelDomain C L.sectionData.radius_le).inter
      (isOpen_upperModelDomain C H.radius_le)).inter
      (hV.preimage (C.flow.continuous_π (original_height_smooth_five S) B.cp))
  · intro x hx
    exact ⟨hx.2, C.flow.f_π (original_height_smooth_five S) (Ioo_subset_Icc_self B.cut_mem) hx.1.1.1.2⟩
  · intro x _
    unfold commonRegularMove RelativeGradientFlow.π
    rw [C.flow.add, show S.f x - B.cp + (B.cp - S.f x) = 0 by ring, C.flow.flow_zero]

theorem exists_originalCommonRegularTube (X : OneCrossing C)
    (hclear : closure (range X.gamma) ⊆ originalCancellationRoom D) :
    Nonempty (OriginalCommonRegularTube X) := by
  obtain ⟨L⟩ := exists_originalLowerModelTube X
  obtain ⟨H⟩ := exists_originalUpperModelTube X
  exact originalCommonRegularTube_of_cuts L H hclear

end Poincare4D.B2S
