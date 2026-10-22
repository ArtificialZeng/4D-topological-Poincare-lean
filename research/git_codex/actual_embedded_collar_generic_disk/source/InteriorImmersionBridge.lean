import EmbeddedGenericDiskTarget
import ActualGlobalExtension
import SourceCoordinates

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff unitInterval
namespace Poincare4D.ActualEmbeddedCollarGenericDisk
open WholeWhitneyCollar CollarFillingInsertion ManifoldRelativeImmersion ManifoldRelativeCompletion
open ActualCollarImmersionBridge ActualRelativeInteriorFilling ActualImmersionSelfPairs
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
attribute [local instance] TopologicalSpace.Opens.instChartedSpace

/-- Same executed large-smoothing/small-immersion construction, retaining the
actual interior output already proved by C2's finite immersion induction. -/
theorem interior_filling_immersion :
∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (r s : ℝ) (O : Opens X)
    (T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,JFour⟯ O)
    (Q : Opens X) (S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,JFour⟯ Q)
    (a : NormalBall r) (b : NormalBall s)
    (A : TubeArcData O T Q S a b) (C : WholeCollar O T Q S a b A)
    (F : C(Lens,X)) (N : Set Plane),
    IsOpen N → frontier lens⊆N → N⊆C.neighborhood →
    (∀ z : Lens, z.val∈N → F z=C.map z.val) →
    (∀ z : Lens, JFour.IsInteriorPoint (F z)) →
    ∃ d : ℂ→X, ContMDiff IPlane JFour ∞ d ∧
      (∀ z∈smallSource, Injective (mfderiv IPlane JFour d z)) ∧
      (∀ z∈smallSource, JFour.IsInteriorPoint (d z)) ∧
      ∃ V : Set Plane, IsOpen V ∧ frontier lens⊆V ∧ V⊆N ∧
        (∀ z∈V, d (planeCoordinates.symm z)=C.map z) ∧
        ∃ H : C(unitInterval×Lens,X),
          (∀ z : Lens, H (0,z)=F z ∧ H (1,z)=d (planeCoordinates.symm z.val)) ∧
          ∀ t (z : Lens), z.val∈V → H (t,z)=F z := by
  intro X _ _ _ _ r s O T Q S a b A C F N hNo hNf hNC hag hinterior
  obtain ⟨δ,V,R,hVo,hVf,hVN,hR,hLR,hδF,hδC,hδI,hfar,hsmooth⟩ :=
    actualGlobalCollarExtensionTarget_holds X r s O T Q S a b A C F N
      hNo hNf hNC hag hinterior
  let f : ℂ→X := δ ∘ planeCoordinates
  have hf : Continuous f := δ.continuous.comp planeCoordinates.continuous
  let B : Set ℂ := planeCoordinates ⁻¹' frontier lens
  have hfrontcompact : IsCompact (frontier lens) :=
    isCompact_lens.of_isClosed_subset isClosed_frontier
      (fun z hz => isClosed_lens.closure_eq ▸ hz.1)
  have hB : IsCompact B := compact_coordinate_preimage hfrontcompact
  let Vc : Set ℂ := planeCoordinates ⁻¹' V
  have hVco : IsOpen Vc := hVo.preimage planeCoordinates.continuous
  have hBV : B⊆Vc := fun _ hz => hVf hz
  obtain ⟨ε,hε,hεV⟩ := hB.exists_cthickening_subset_open hVco hBV
  let P : Set ℂ := thickening ε B
  let K : Set ℂ := cthickening (ε/2) B
  have hKP : K⊆P := cthickening_subset_thickening' hε (half_lt_self hε) B
  have hPV : P⊆Vc := (thickening_subset_cthickening ε B).trans hεV
  let Big : Set ℂ := planeCoordinates ⁻¹' closedBall 0 (R+1)
  let Bad : Set ℂ := (planeCoordinates ⁻¹' closedBall 0 R) \ P
  let U : Set ℂ := (planeCoordinates ⁻¹' ball 0 (R+1)) \ K
  have hBig : IsCompact Big := compact_coordinate_preimage (isCompact_closedBall _ _)
  have hBad : IsCompact Bad := (compact_coordinate_preimage (isCompact_closedBall _ _)).diff
    isOpen_thickening
  have hU : IsOpen U := (isOpen_ball.preimage planeCoordinates.continuous).sdiff isClosed_cthickening
  have hBadU : Bad⊆U := by
    intro z hz
    refine ⟨?_,fun hk=>hz.2 (hKP hk)⟩
    change dist (planeCoordinates z) 0<R+1
    have hh : dist (planeCoordinates z) 0≤R := hz.1
    linarith
  have hUBig : U⊆Big := fun _ hz => ball_subset_closedBall hz.1
  have hfSmooth : ∀ z, z∉Bad → ContMDiffAt IPlane JFour ∞ f z := by
    intro z hz
    apply smooth_to_complex δ z
    by_cases hr : planeCoordinates z∈closedBall 0 R
    · have hp : z∈P := by
        by_contra hn
        exact hz ⟨hr,hn⟩
      exact hsmooth _ (Or.inl (hPV hp))
    · have hh : R<‖planeCoordinates z‖ := by
        simpa only [mem_closedBall,dist_zero_right,not_le] using hr
      exact hsmooth _ (Or.inr hh)
  obtain ⟨a₁,ha₁,ha₁I,hrep₁⟩ := finiteSmoothingTarget_holds X f hf Big Bad U
    hBig hBad hU hBadU hUBig hfSmooth (fun z _ => hδI (planeCoordinates z))
  have hrepData := hrep₁
  obtain ⟨_,C₁,hC₁,hC₁U,hfix₁,_⟩ := hrepData
  let Qc : Set ℂ := Vc \ C₁
  have hQc : IsOpen Qc := hVco.sdiff hC₁.isClosed
  have hBQ : B⊆Qc := by
    intro z hz
    refine ⟨hBV hz,?_⟩
    intro hc
    exact (hC₁U hc).2 (self_subset_cthickening B hz)
  have hRankQ : ∀ z∈Qc, Injective (mfderiv IPlane JFour a₁ z) := by
    intro z hz
    have hEqδ : f=ᶠ[𝓝 z] (C.map ∘ planeCoordinates) :=
      Filter.eventually_of_mem (hVco.mem_nhds hz.1) (fun w hw => hδC _ hw)
    have hEq := (hfix₁ z hz.2).trans hEqδ
    rw [hEq.mfderiv_eq]
    exact rank_to_complex C.map z
      (C.smooth.contMDiffAt (C.open_neighborhood.mem_nhds (hNC (hVN hz.1))))
      (C.rank _ (hNC (hVN hz.1)))
  obtain ⟨η,hη,hηQ⟩ := hB.exists_cthickening_subset_open hQc hBQ
  let K₂ : Set ℂ := cthickening η B
  let Small : Set ℂ := planeCoordinates ⁻¹' lens
  let U₂ : Set ℂ := (planeCoordinates ⁻¹' interior lens) \ K₂
  have hSmall : IsCompact Small := compact_coordinate_preimage isCompact_lens
  have hU₂ : IsOpen U₂ := (isOpen_interior.preimage planeCoordinates.continuous).sdiff
    isClosed_cthickening
  have hU₂Small : U₂⊆Small := by
    intro z hz
    change planeCoordinates z∈lens
    exact interior_subset hz.1
  have hSmallBig : Small⊆Big := by
    intro z hz
    have hh : dist (planeCoordinates z) 0<R := hLR hz
    change dist (planeCoordinates z) 0≤R+1
    linarith
  have hOldRank : ∀ z∈Small, z∉U₂ → Injective (mfderiv IPlane JFour a₁ z) := by
    intro z hz hn
    apply hRankQ z
    by_cases hi : planeCoordinates z∈interior lens
    · apply hηQ
      by_contra hk
      exact hn ⟨hi,hk⟩
    · exact hBQ ⟨subset_closure hz,hi⟩
  obtain ⟨d₁,hd₁,hrank,hd₁int,hrep₂⟩ := finite_immersion_with_interior a₁ ha₁ Small U₂
    hSmall hU₂ hOldRank (fun z hz => ha₁I z (hSmallBig hz))
  have hrep := relativeReplacement_trans hf hrep₁ hrep₂
  obtain ⟨_,_,_,_,_,H,hEnd,hHfix⟩ := hrep
  let Z : Set ℂ := Vc∩(interior K∩interior K₂)
  have hZo : IsOpen Z := hVco.inter (isOpen_interior.inter isOpen_interior)
  have hBZ : B⊆Z := by
    intro z hz
    exact ⟨hBV hz,
      thickening_subset_interior_cthickening _ _ (self_subset_thickening (half_pos hε) B hz),
      thickening_subset_interior_cthickening _ _ (self_subset_thickening hη B hz)⟩
  have hZfix : ∀ z∈Z, z∉U∪U₂ := by
    intro z hz hu
    rcases hu with hu | hu
    · exact hu.2 (interior_subset hz.2.1)
    · exact hu.2 (interior_subset hz.2.2)
  let W : Set Plane := planeCoordinates.symm ⁻¹' Z
  have hWo : IsOpen W := hZo.preimage planeCoordinates.symm.continuous
  have hWf : frontier lens⊆W := by
    intro z hz
    apply hBZ
    change planeCoordinates (planeCoordinates.symm z)∈frontier lens
    rwa [planeCoordinates.apply_symm_apply]
  have hWV : W⊆V := by
    intro z hz
    have hh : planeCoordinates (planeCoordinates.symm z)∈V := hz.1
    simpa only [planeCoordinates.apply_symm_apply] using hh
  have hdC : ∀ z∈W, d₁ (planeCoordinates.symm z)=C.map z := by
    intro z hz
    have he := ((hEnd (planeCoordinates.symm z)).2).symm.trans
      (hHfix 1 (planeCoordinates.symm z) (hZfix _ hz))
    calc
      d₁ (planeCoordinates.symm z)=δ (planeCoordinates (planeCoordinates.symm z)) := he
      _=C.map z := by rw [planeCoordinates.apply_symm_apply]; exact hδC z (hWV hz)
  let H₀ : C(unitInterval×Lens,X) := H.comp
    ⟨fun p => (p.1,planeCoordinates.symm p.2.val),
      continuous_fst.prodMk (planeCoordinates.symm.continuous.comp
        (continuous_subtype_val.comp continuous_snd))⟩
  refine ⟨d₁,hd₁,hrank,hd₁int,W,hWo,hWf,hWV.trans hVN,hdC,H₀,?_,?_⟩
  · intro z
    refine ⟨?_,(hEnd (planeCoordinates.symm z.val)).2⟩
    change H (0,planeCoordinates.symm z.val)=F z
    rw [(hEnd _).1]
    change δ (planeCoordinates (planeCoordinates.symm z.val))=F z
    rw [planeCoordinates.apply_symm_apply]
    exact hδF z
  · intro t z hz
    change H (t,planeCoordinates.symm z.val)=F z
    rw [hHfix t _ (hZfix _ hz)]
    change δ (planeCoordinates (planeCoordinates.symm z.val))=F z
    rw [planeCoordinates.apply_symm_apply]
    exact hδF z

end Poincare4D.ActualEmbeddedCollarGenericDisk
