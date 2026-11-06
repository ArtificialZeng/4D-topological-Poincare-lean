import NativeWhitneyCollarToImmersionLiteral
import NativeWhitneyCollarFillingInsertionCore
import LensGlobalExtension
import SourceCoordinates
import ManifoldRelativeFinal
import DifferentialGeometry.Topology.Manifold.LocalDiffeomorph.Open

noncomputable section
set_option autoImplicit false
open Set Function Filter Metric Topology
open scoped Manifold ContDiff unitInterval

namespace Poincare4D.ActualNativeWhitneyCollarToImmersion
open WholeWhitneyCollar CollarFillingInsertion
open ManifoldRelativeImmersion ManifoldRelativeCompletion ActualCollarImmersionBridge
open ActualNativeWhitneyCollarFillingInsertion (nativeWhitneyCollarFillingInsertionTarget_holds)
attribute [local instance] TopologicalSpace.Opens.instChartedSpace

/-- Keep the actual interiority field of the existing finite immersion family. -/
private theorem finite_immersion_with_interior
    (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (δ : ℂ → X) (hδ : ContMDiff IPlane JFour ∞ δ) (S U : Set ℂ)
    (hS : IsCompact S) (hU : IsOpen U)
    (himm : ∀ z ∈ S, z ∉ U → Injective (mfderiv IPlane JFour δ z))
    (hinterior : ∀ z ∈ S, JFour.IsInteriorPoint (δ z)) :
    ∃ d : ℂ → X, ContMDiff IPlane JFour ∞ d ∧
      (∀ z ∈ S, Injective (mfderiv IPlane JFour d z)) ∧
      (∀ z ∈ S, JFour.IsInteriorPoint (d z)) ∧ RelativeReplacement δ d U := by
  let Q := {z ∈ S | ¬Injective (mfderiv IPlane JFour δ z)}
  obtain ⟨hQ,hQU⟩ := compact_native_bad_rank δ hδ hS himm hinterior
  obtain ⟨ι,hι,p,hcover,hroom,hchart⟩ := choose_chart_patches δ hδ.continuous hQ hU hQU
    (fun z hz => hinterior z hz.1)
  let : Fintype ι := hι
  let W := ⋃ i, p.inner i
  let A₀ := S \ W
  have hW : IsOpen W := isOpen_iUnion p.inner_open
  have hA₀ : IsCompact A₀ := hS.diff hW
  have himmA₀ : ∀ z ∈ A₀, Injective (mfderiv IPlane JFour δ z) := by
    intro z hz
    by_contra hn
    exact hz.2 (hcover ⟨hz.1,hn⟩)
  obtain ⟨d,hd,hdimm,_,hdInterior,hrep⟩ :=
    finite_family_immersion δ hδ p hA₀ himmA₀ hroom hchart hinterior
  refine ⟨d,hd,?_,hdInterior,hrep⟩
  intro z hz
  apply hdimm z
  by_cases hw : z ∈ W
  · obtain ⟨i,hi⟩ := mem_iUnion.mp hw
    exact Or.inr (mem_iUnion.mpr ⟨i,p.inner_core i hi⟩)
  · exact Or.inl ⟨hz,hw⟩

theorem nativeWhitneyCollarToImmersionTarget_holds :
    nativeWhitneyCollarToImmersionTarget := by
  intro X _ _ _ _ F U C hU hFront hSmoothC hRankC hEmbedC hFin hAgree
  obtain ⟨F',N,hNo,hNf,hNU,_hCint,hF'int,hF'C,hF'Front,_hF'Diam,_hF'Upper,
    HIns,hInsEnd,hInsInterior,hInsFixed⟩ :=
    nativeWhitneyCollarFillingInsertionTarget_holds X F U C hU hFront
      hSmoothC.continuousOn hFin hAgree
  let Int : Set X := {x | JFour.IsInteriorPoint x}
  have hInt : IsOpen Int := JFour.isOpen_interior (n := ∞) (by simp)
  let Ω : TopologicalSpace.Opens X := ⟨Int,hInt⟩
  have hIncSmooth : ContMDiff JFour JFour ∞ (Subtype.val : Ω → X) :=
    contMDiff_subtype_val (U := Ω)
  have hIncLocal : IsLocalDiffeomorph JFour JFour ∞ (Subtype.val : Ω → X) :=
    DifferentialGeometry.isLocalDiffeomorph_subtype_val Ω
  have hIncInj (x : Ω) : Injective (mfderiv JFour JFour (Subtype.val : Ω → X) x) :=
    (hIncLocal.isInvertible_mfderiv (by simp) x).injective
  have hOmegaInterior (x : Ω) : JFour.IsInteriorPoint x :=
    JFour.isInteriorPoint_iff_isInteriorPoint_val.mpr x.property
  obtain ⟨δ,V,hVo,hVf,hVN,hδF,hδC,hδI,x₀,hFar⟩ :=
    lens_global_extension F' C N hNo hNf (hSmoothC.continuousOn.mono hNU)
      hF'C Int hInt hF'int
  have hδSmooth (z : Plane) (hz : z ∈ V ∨ 3 < ‖z‖) : ContMDiffAt planeModel JFour ∞ δ z := by
    rcases hz with hz | hz
    · have hCz := hSmoothC.contMDiffAt (hU.mem_nhds (hNU (hVN hz)))
      exact hCz.congr_of_eventuallyEq (Filter.eventually_of_mem (hVo.mem_nhds hz) hδC)
    · have ho : IsOpen {w : Plane | 3 < ‖w‖} := isOpen_lt continuous_const continuous_norm
      exact contMDiffAt_const.congr_of_eventuallyEq
        (Filter.eventually_of_mem (ho.mem_nhds hz) hFar)
  let f : ℂ → Ω := fun z => ⟨δ (planeCoordinates z),hδI (planeCoordinates z)⟩
  have hf : Continuous f := (δ.continuous.comp planeCoordinates.continuous).subtype_mk _
  have hfSmoothAt (z : ℂ) (hz : planeCoordinates z ∈ V ∨ 3 < ‖planeCoordinates z‖) :
      ContMDiffAt IPlane JFour ∞ f z :=
    (ContMDiffAt.subtypeVal_comp_iff Ω f z).mp (smooth_to_complex δ z (hδSmooth _ hz))
  let B : Set ℂ := planeCoordinates ⁻¹' frontier lens
  have hFrontCompact : IsCompact (frontier lens) :=
    isCompact_lens.of_isClosed_subset isClosed_frontier
      (fun z hz => isClosed_lens.closure_eq ▸ hz.1)
  have hB : IsCompact B := compact_coordinate_preimage hFrontCompact
  let Vc : Set ℂ := planeCoordinates ⁻¹' V
  have hVco : IsOpen Vc := hVo.preimage planeCoordinates.continuous
  have hBV : B ⊆ Vc := fun _ hz => hVf hz
  obtain ⟨ε,hε,hεV⟩ := hB.exists_cthickening_subset_open hVco hBV
  let P : Set ℂ := thickening ε B
  let K : Set ℂ := cthickening (ε/2) B
  have hKP : K ⊆ P := cthickening_subset_thickening' hε (half_lt_self hε) B
  have hPV : P ⊆ Vc := (thickening_subset_cthickening ε B).trans hεV
  let Big : Set ℂ := planeCoordinates ⁻¹' closedBall 0 4
  let Bad : Set ℂ := (planeCoordinates ⁻¹' closedBall 0 3) \ P
  let U₁ : Set ℂ := (planeCoordinates ⁻¹' ball 0 4) \ K
  have hBig : IsCompact Big := compact_coordinate_preimage (isCompact_closedBall _ _)
  have hBad : IsCompact Bad := (compact_coordinate_preimage (isCompact_closedBall _ _)).diff
    isOpen_thickening
  have hU₁ : IsOpen U₁ := (isOpen_ball.preimage planeCoordinates.continuous).sdiff isClosed_cthickening
  have hBadU : Bad ⊆ U₁ := by
    intro z hz
    refine ⟨?_,fun hk => hz.2 (hKP hk)⟩
    change dist (planeCoordinates z) 0 < 4
    have hh : dist (planeCoordinates z) 0 ≤ 3 := hz.1
    linarith
  have hUBig : U₁ ⊆ Big := fun _ hz => ball_subset_closedBall hz.1
  have hfSmooth : ∀ z, z ∉ Bad → ContMDiffAt IPlane JFour ∞ f z := by
    intro z hz
    apply hfSmoothAt z
    by_cases hr : planeCoordinates z ∈ closedBall 0 3
    · have hp : z ∈ P := by
        by_contra hn
        exact hz ⟨hr,hn⟩
      exact Or.inl (hPV hp)
    · exact Or.inr (by simpa only [mem_closedBall,dist_zero_right,not_le] using hr)
  obtain ⟨a₁,ha₁,_ha₁I,hRep₁⟩ := finiteSmoothingTarget_holds Ω f hf Big Bad U₁
    hBig hBad hU₁ hBadU hUBig hfSmooth (fun z _ => hOmegaInterior (f z))
  have hRep₁Fields : RelativeReplacement f a₁ U₁ := hRep₁
  obtain ⟨_,C₁,hC₁,hC₁U,hFix₁,_⟩ := hRep₁Fields
  let Qc : Set ℂ := Vc \ C₁
  have hQc : IsOpen Qc := hVco.sdiff hC₁.isClosed
  have hBQ : B ⊆ Qc := by
    intro z hz
    refine ⟨hBV hz,?_⟩
    intro hc
    exact (hC₁U hc).2 (self_subset_cthickening B hz)
  have hRankQ (z : ℂ) (hz : z ∈ Qc) : Injective (mfderiv IPlane JFour a₁ z) := by
    rw [(hFix₁ z hz.2).mfderiv_eq]
    have hEqδ : ((Subtype.val : Ω → X) ∘ f) =ᶠ[𝓝 z] (C ∘ planeCoordinates) :=
      Filter.eventually_of_mem (hVco.mem_nhds hz.1) (fun w hw => hδC _ hw)
    have hCz := hNU (hVN hz.1)
    have hRank : Injective (mfderiv IPlane JFour ((Subtype.val : Ω → X) ∘ f) z) := by
      rw [hEqδ.mfderiv_eq]
      exact rank_to_complex C z (hSmoothC.contMDiffAt (hU.mem_nhds hCz)) (hRankC _ hCz)
    rw [mfderiv_comp z (hIncSmooth.mdifferentiableAt (by simp))
      ((hfSmoothAt z (Or.inl hz.1)).mdifferentiableAt (by simp))] at hRank
    intro v w he
    exact hRank (congrArg (mfderiv JFour JFour (Subtype.val : Ω → X) (f z)) he)
  obtain ⟨η,hη,hηQ⟩ := hB.exists_cthickening_subset_open hQc hBQ
  let K₂ : Set ℂ := cthickening η B
  let Small : Set ℂ := planeCoordinates ⁻¹' lens
  let U₂ : Set ℂ := (planeCoordinates ⁻¹' interior lens) \ K₂
  have hSmall : IsCompact Small := compact_coordinate_preimage isCompact_lens
  have hU₂ : IsOpen U₂ := (isOpen_interior.preimage planeCoordinates.continuous).sdiff
    isClosed_cthickening
  have hOldRank (z : ℂ) (hz : z ∈ Small) (hn : z ∉ U₂) : Injective (mfderiv IPlane JFour a₁ z) := by
    apply hRankQ z
    by_cases hi : planeCoordinates z ∈ interior lens
    · apply hηQ
      by_contra hk
      exact hn ⟨hi,hk⟩
    · exact hBQ ⟨subset_closure hz,hi⟩
  obtain ⟨d₁,hd₁,hrank,_hd₁Interior,hRep₂⟩ := finite_immersion_with_interior Ω a₁ ha₁
    Small U₂ hSmall hU₂ hOldRank (fun z _ => hOmegaInterior (a₁ z))
  obtain ⟨_,_,_,_,_,G,hEnd,hFix⟩ := relativeReplacement_trans hf hRep₁ hRep₂
  let Z : Set ℂ := Vc ∩ (interior K ∩ interior K₂)
  have hZo : IsOpen Z := hVco.inter (isOpen_interior.inter isOpen_interior)
  have hBZ : B ⊆ Z := by
    intro z hz
    exact ⟨hBV hz,
      thickening_subset_interior_cthickening _ _ (self_subset_thickening (half_pos hε) B hz),
      thickening_subset_interior_cthickening _ _ (self_subset_thickening hη B hz)⟩
  have hZFix (z : ℂ) (hz : z ∈ Z) : z ∉ U₁ ∪ U₂ := by
    intro hu
    rcases hu with hu | hu
    · exact hu.2 (interior_subset hz.2.1)
    · exact hu.2 (interior_subset hz.2.2)
  let W : Set Plane := planeCoordinates.symm ⁻¹' Z
  have hWo : IsOpen W := hZo.preimage planeCoordinates.symm.continuous
  have hWf : frontier lens ⊆ W := by
    intro z hz
    apply hBZ
    change planeCoordinates (planeCoordinates.symm z) ∈ frontier lens
    rwa [planeCoordinates.apply_symm_apply]
  have hWV : W ⊆ V := by
    intro z hz
    have h : planeCoordinates (planeCoordinates.symm z) ∈ V := hz.1
    simpa only [planeCoordinates.apply_symm_apply] using h
  have hWU : W ⊆ U := hWV.trans (hVN.trans hNU)
  let dℂ : ℂ → X := Subtype.val ∘ d₁
  have hdℂ : ContMDiff IPlane JFour ∞ dℂ := hIncSmooth.comp hd₁
  let d : Plane → X := dℂ ∘ planeCoordinates.symm
  have hd : ContMDiff planeModel JFour ∞ d := smooth_to_plane dℂ hdℂ
  have hdInt (z : Plane) : JFour.IsInteriorPoint (d z) := (d₁ (planeCoordinates.symm z)).property
  have hdRank (z : Plane) (hz : z ∈ lens) : Injective (mfderiv planeModel JFour d z) := by
    apply rank_to_plane dℂ hdℂ z
    have hzSmall : planeCoordinates.symm z ∈ Small := by
      change planeCoordinates (planeCoordinates.symm z) ∈ lens
      rwa [planeCoordinates.apply_symm_apply]
    change Injective (mfderiv IPlane JFour ((Subtype.val : Ω → X) ∘ d₁) (planeCoordinates.symm z))
    rw [mfderiv_comp _ (hIncSmooth.mdifferentiableAt (by simp)) (hd₁.mdifferentiableAt (by simp))]
    exact (hIncInj _).comp (hrank _ hzSmall)
  have hdC (z : Plane) (hz : z ∈ W) : d z = C z := by
    have he := ((hEnd (planeCoordinates.symm z)).2).symm.trans
      (hFix 1 (planeCoordinates.symm z) (hZFix _ hz))
    change (d₁ (planeCoordinates.symm z)).val = C z
    rw [he]
    change δ (planeCoordinates (planeCoordinates.symm z)) = C z
    rw [planeCoordinates.apply_symm_apply]
    exact hδC z (hWV hz)
  have hEmb : IsEmbedding (fun z : W => d z.val) := by
    have he : (fun z : W => d z.val) = (fun z : U => C z.val) ∘ Set.inclusion hWU := by
      funext z
      exact hdC _ z.property
    rw [he]
    exact hEmbedC.comp (IsEmbedding.inclusion hWU)
  let HLift : C(unitInterval × Lens,Ω) := G.comp
    ⟨fun p => (p.1,planeCoordinates.symm p.2.val),
      continuous_fst.prodMk (planeCoordinates.symm.continuous.comp
        (continuous_subtype_val.comp continuous_snd))⟩
  let H' : C(unitInterval × Lens,X) := ⟨fun p => (HLift p).val,
    continuous_subtype_val.comp HLift.continuous⟩
  have hH'0 (z : Lens) : H' (0,z) = F' z := by
    change (G (0,planeCoordinates.symm z.val)).val = F' z
    rw [(hEnd _).1]
    change δ (planeCoordinates (planeCoordinates.symm z.val)) = F' z
    rw [planeCoordinates.apply_symm_apply]
    exact hδF z
  have hH'1 (z : Lens) : H' (1,z) = d z.val := by
    change (G (1,planeCoordinates.symm z.val)).val = (d₁ (planeCoordinates.symm z.val)).val
    rw [(hEnd _).2]
  have hH'Fix (t : unitInterval) (z : Lens) (hz : z.val ∈ frontier lens) : H' (t,z) = F z := by
    change (G (t,planeCoordinates.symm z.val)).val = F z
    rw [hFix t _ (hZFix _ (hWf hz))]
    change δ (planeCoordinates (planeCoordinates.symm z.val)) = F z
    rw [planeCoordinates.apply_symm_apply]
    exact (hδF z).trans (hF'Front z hz)
  let Fd : C(Lens,X) := ⟨fun z => d z.val, hd.continuous.comp continuous_subtype_val⟩
  let H₀ : ContinuousMap.Homotopy F F' :=
    { toContinuousMap := HIns, map_zero_left := fun z => (hInsEnd z).1,
      map_one_left := fun z => (hInsEnd z).2 }
  let H₁ : ContinuousMap.Homotopy F' Fd :=
    { toContinuousMap := H', map_zero_left := hH'0, map_one_left := hH'1 }
  let H := H₀.trans H₁
  refine ⟨d,W,hd,hdInt,hdRank,hWo,hWf,hWU,hdC,hEmb,?_,?_,H.toContinuousMap,
    fun z => ⟨H.map_zero_left z,H.map_one_left z⟩,?_,?_⟩
  · intro t
    have hf := (lens_frontier_iff (lensDiam t)).mpr (Or.inl rfl)
    exact (hdC _ (hWf hf)).trans (hAgree _ hf)
  · intro t
    have hf := (lens_frontier_iff (lensUpper t)).mpr (Or.inr rfl)
    exact (hdC _ (hWf hf)).trans (hAgree _ hf)
  · rintro ⟨t,z⟩
    change JFour.IsInteriorPoint (H (t,z))
    rw [ContinuousMap.Homotopy.trans_apply]
    split_ifs
    · exact hInsInterior _
    · exact (HLift _).property
  · intro t z hz
    change H (t,z) = F z
    rw [ContinuousMap.Homotopy.trans_apply]
    split_ifs
    · exact hInsFixed _ z hz
    · exact hH'Fix _ z hz

end Poincare4D.ActualNativeWhitneyCollarToImmersion
#print axioms Poincare4D.ActualNativeWhitneyCollarToImmersion.nativeWhitneyCollarToImmersionTarget_holds
