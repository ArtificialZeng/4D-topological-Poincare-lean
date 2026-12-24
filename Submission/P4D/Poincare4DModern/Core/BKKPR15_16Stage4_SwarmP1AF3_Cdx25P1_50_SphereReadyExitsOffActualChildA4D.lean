import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25P1_49_SimultaneousExitsOffActualChildA4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_53_WideIncomingJoin4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Exact native sphere-ready departure widths can be chosen in
prescribed meridian rooms on the unchanged selected wide body.
This preserves the actual longitude family and the chosen sphere
at each puncture; no incoming connector is assumed or constructed. -/
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 2500000
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}
  {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv} {outCaps : Sub24OutwardCaps Qv hLift}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1}
  {G : Cdx25p1CorridorGenericFamily sep} {Sel : Extra05EPunctureSelection G}

/-- The actual sphere-ready collar is downward closed in its width. -/
theorem cdx25p1_wideExitReady_restrict
    (D : CdxUltra25SelectedWideBodyData Sel)
    (i : Cdx25p1SelectedBodyPuncIdx D) {k : Qv.Q.S.κ}
    (Sph : S31CSub25PuncturedDualSphereV2 Qv hLift S1 sep
      (⋃ y, (D.B.branch y).bodyEnv) k)
    {d e : ℝ} (h : Cdx25BWideExitReady D.B i.1 (D.f i.1 i.2) Sph d)
    (he : 0 < e) (hed : e ≤ d) :
    Cdx25BWideExitReady D.B i.1 (D.f i.1 i.2) Sph e := by
  rcases h with ⟨hd,hd',hOpen,hExact,hSphere,hSmall⟩
  obtain ⟨hMono,hMonoOpen⟩ := cdx25B_exit_image_mono hd hd' he hed
  let F := cdxUltra25_widePlanTEnd D.W.old (cdx25p1_selectedPunc D i.1 i.2)
    (D.GN.glued (cdx25p1_selectedPunc D i.1 i.2)).sgnV1
  have hSub : (F ∘ cdxUltra25_meridianExitAnnulusModel e) '' cdx25B_annulus ⊆
      (F ∘ cdxUltra25_meridianExitAnnulusModel d) '' cdx25B_annulus := by
    rintro _ ⟨z,hz,rfl⟩
    obtain ⟨w,hw,heq⟩ := hMono ⟨z,hz,rfl⟩
    exact ⟨w,hw,congrArg F heq⟩
  have hSubOpen : (F ∘ cdxUltra25_meridianExitAnnulusModel e) '' cdx25B_openAnnulus ⊆
      (F ∘ cdxUltra25_meridianExitAnnulusModel d) '' cdx25B_openAnnulus := by
    rintro _ ⟨z,hz,rfl⟩
    obtain ⟨w,hw,heq⟩ := hMonoOpen ⟨z,hz,rfl⟩
    exact ⟨w,hw,congrArg F heq⟩
  exact ⟨he,hed.trans hd',hOpen.mono_left hSubOpen,hExact.mono_left hSub,
    hSphere.mono_left hSub,hSmall.mono hSub⟩

def cdx25p1_nativeExit (D : CdxUltra25SelectedWideBodyData Sel)
    (i : Cdx25p1SelectedBodyPuncIdx D) (d : ℝ) : Euc4 → M :=
  let p := cdx25p1_selectedPunc D i.1 i.2
  cdxUltra25_widePlanTEnd D.W.old p (D.GN.glued p).sgnV1 ∘
    cdxUltra25_meridianExitAnnulusModel d

/-- The chosen V2 sphere can be kept while the actual native departure
is shortened into an arbitrary open room around its full seam. -/
theorem cdx25p1_sphereReady_exit_in_room
    (D : CdxUltra25SelectedWideBodyData Sel)
    (i : Cdx25p1SelectedBodyPuncIdx D) {k : Qv.Q.S.κ}
    (Sph : S31CSub25PuncturedDualSphereV2 Qv hLift S1 sep
      (⋃ y, (D.B.branch y).bodyEnv) k)
    (U : Set M) (hU : IsOpen U)
    (hSeam : cdx25p1_meridianSeam D (cdx25p1_selectedPunc D i.1 i.2) ⊆ U)
    {b : ℝ} (hb : 0 < b) :
    ∃ d : ℝ, d ≤ b ∧
      Cdx25BWideExitReady D.B i.1 (D.f i.1 i.2) Sph d ∧
      cdx25p1_nativeExit D i d '' cdx25B_annulus ⊆ U := by
  let p := cdx25p1_selectedPunc D i.1 i.2
  let F := cdxUltra25_widePlanTEnd D.W.old p (D.GN.glued p).sgnV1
  obtain ⟨d₀,hReady⟩ := cdx25B_wide_exit_ready_exists D.B i.1 (D.f i.1 i.2) Sph
  obtain ⟨e,he,he',hRoom⟩ := cdxUltra25_wide_framed_exit_shrink_closed F
    (D.W.regular p (D.GN.glued p).sgnV1).1.continuousOn Uᶜ hU.isClosed_compl
    (Set.disjoint_left.mpr fun _ hz hbad => hbad (hSeam hz))
  let d := min d₀ (min e b)
  have hd : 0 < d := lt_min hReady.1 (lt_min he hb)
  have hdd₀ : d ≤ d₀ := min_le_left _ _
  have hde : d ≤ e := (min_le_right _ _).trans (min_le_left _ _)
  have hdb : d ≤ b := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨d,hdb,cdx25p1_wideExitReady_restrict D i Sph hReady hd hdd₀,?_⟩
  rintro _ ⟨z,hz,rfl⟩
  obtain ⟨q,_,hq⟩ := cdx25B_exit_annulus_param hd (hde.trans he') z hz
  obtain ⟨q',_,hq'⟩ := cdx25p1_wideExit_restrict he hd hde q
  change F (cdxUltra25_meridianExitAnnulusModel d z) ∈ U
  rw [hq,hq']
  exact not_not.mp (hRoom q')

/-- Simultaneous native sphere-ready annuli avoiding the entire actual
ChildA family, with any prescribed positive upper width bound. The
spheres are indexed by the very same literal body genera. -/
theorem cdx25p1_simultaneous_sphereReady_exits_off_actualChildA
    (D : CdxUltra25SelectedWideBodyData Sel)
    (CA : Extra05ESub25ChildAData D.Body)
    (k : Cdx25p1SelectedBodyPuncIdx D → Qv.Q.S.κ)
    (Sph : ∀ i : Cdx25p1SelectedBodyPuncIdx D,
      S31CSub25PuncturedDualSphereV2 Qv hLift S1 sep
        (⋃ y, (D.B.branch y).bodyEnv) (k i))
    (b : Cdx25p1SelectedBodyPuncIdx D → ℝ) (hb : ∀ i, 0 < b i) :
    ∃ d : Cdx25p1SelectedBodyPuncIdx D → ℝ,
      (∀ i, d i ≤ b i ∧
        Cdx25BWideExitReady D.B i.1 (D.f i.1 i.2) (Sph i) (d i) ∧
        Disjoint (cdx25p1_nativeExit D i (d i) '' cdx25B_annulus)
          (cdx25p1_actualChildAFullUnion D CA)) ∧
      LocallyFinite (fun i => cdx25p1_nativeExit D i (d i) '' cdx25B_annulus) ∧
      Pairwise (fun i j => Disjoint (cdx25p1_nativeExit D i (d i) '' cdx25B_annulus)
        (cdx25p1_nativeExit D j (d j) '' cdx25B_annulus)) := by
  let Z := cdx25p1_actualChildAFullUnion D CA
  obtain ⟨hZ,hZavoid⟩ := cdx25p1_actualChildAFull_closed_clear_meridianSeams D CA
  obtain ⟨U,hU,hSeam,hLF,hPW⟩ := cdx25p1_exists_simultaneous_meridian_rooms D
  let f := cdx25p1_selectedPuncEquiv D
  have hRoom (i : Cdx25p1SelectedBodyPuncIdx D) :
      cdx25p1_meridianSeam D (cdx25p1_selectedPunc D i.1 i.2) ⊆ U (f i) ∩ Zᶜ := by
    intro z hz
    exact ⟨hSeam (f i) hz,Set.disjoint_left.mp (hZavoid i) hz⟩
  choose d hd hReady hSub using fun i : Cdx25p1SelectedBodyPuncIdx D =>
    cdx25p1_sphereReady_exit_in_room D i (Sph i) (U (f i) ∩ Zᶜ)
      ((hU (f i)).inter hZ.isOpen_compl) (hRoom i) (hb i)
  exact ⟨d,fun i => ⟨hd i,hReady i,Set.disjoint_left.mpr fun _ hz => (hSub i hz).2⟩,
    (hLF.comp_injective f.injective).subset (fun i => (hSub i).trans inter_subset_left),
    fun i j hij => (hPW (fun hf => hij (f.injective hf))).mono
      ((hSub i).trans inter_subset_left) ((hSub j).trans inter_subset_left)⟩

#print axioms cdx25p1_wideExitReady_restrict
#print axioms cdx25p1_nativeExit
#print axioms cdx25p1_sphereReady_exit_in_room
#print axioms cdx25p1_simultaneous_sphereReady_exits_off_actualChildA
end Poincare4DModern.Core
