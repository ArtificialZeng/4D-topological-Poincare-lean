import OriginalTwoCapUnitNativeTarget
import TwoCapSphereCore

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Metric Topology
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualOriginalTwoCapUnitNative
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open ThreeStageSmoothAtlas ThreeStageSmoothAtlas.Incoming
open ManifoldRelativeImmersion (IPlane JFour ICoord)
open ActualFixedSheetTransverseStep (SphereModel)
open ActualSmoothMorseNormalProducts DifferentialGeometry.Topology
open ActualOriginalC3TransverseAssembly ActualThirdCoreTrack
open ActualOriginalImmersionCapPair ActualPhaseLiftCompression
open ActualTruncatedThirdCoreIncidence (betaPt)
open ActualIncomingJointCollar ActualRoundedCompressionProfiles
open ActualCompressionCapPairing ActualTwoCapCompressionSphere
open ActualSelectedTwoCapNoncapLedger ActualIncomingNativeCutNextSpec

/-- Fixed-profile geometry is supplied by the existing actual cap rank,
smooth pasting and middle formula; no sphere-rank or mark success is assumed. -/
theorem selected_sphere_geometry
    {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
    [IsManifold JFour ∞ X]
    (c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞)
    (R ε δ a b : ℝ) (hR : 0<R) (hε : 0<ε) (hεR : ε<R) (hsmall : ε<1/4)
    (hsrc : NativeImmersedCap.annulus R⊆c.source)
    (β : Circle) (hδ : 0<δ) (hδπ : δ<Real.pi/4)
    (hP : fixedProfileFacts ε δ a b)
    (dl du : ℂ → X) (hdl : ContMDiff IPlane JFour ∞ dl) (hdu : ContMDiff IPlane JFour ∞ du)
    (hrl : ∀ z∈closedBall (0:ℂ) 1,Injective (mfderiv IPlane JFour dl z))
    (hru : ∀ z∈closedBall (0:ℂ) 1,Injective (mfderiv IPlane JFour du z))
    (hcl : ∀ z : ℂ,|‖z‖-1|<ε → dl z=c (z,(β:ℂ)))
    (hcu : ∀ z : ℂ,|‖z‖-1|<ε → du z=c (z,(β:ℂ))) :
    let S := twoCapCompressionMap c dl du ε β (phaseClock δ b) (radialProfile a b)
    ContMDiff SphereModel JFour ∞ S ∧
    (∀ p : CellBoundary 3,Injective (mfderiv SphereModel JFour S p)) ∧
    (∀ q : CellBoundary 3,|CompressionSphere.sh q|≤a →
      S q=c ((CompressionSphere.cylDir q:ℂ),(β:ℂ)*phase (phaseClock δ b (CompressionSphere.sh q)))) := by
  dsimp only
  have hδπ' : δ<Real.pi := by linarith [Real.pi_pos]
  obtain ⟨hJl,hlo,_⟩ := actual_fixed_profile_cap_rank c R ε hR hε hεR hsmall hsrc
    β δ a b hδ hδπ' hP dl hdl hrl hcl
  obtain ⟨hJu,_,hup⟩ := actual_fixed_profile_cap_rank c R ε hR hε hεR hsmall hsrc
    β δ a b hδ hδπ' hP du hdu hru hcu
  rcases hP with ⟨ha,hab,hbh,hθ,hell,_hpos,_hlow,_hhigh,_hclock,_houter,_hinner,hm⟩
  have hb : 0<b := ha.trans hab
  refine ⟨two_cap_sphere_smooth c dl du hε hb β _ _ hm hθ hell hJl hJu,
    two_cap_sphere_rank c dl du hε hb β _ _ hm hlo hup,?_⟩
  intro q hq
  rw [two_cap_middle_eq c dl du hε β _ _ hm q (hq.trans hab.le)]
  exact roundedCompression_middle_mark c dl hε β hab hbh q hq

/-- The real expanded opposing singleton supplies the transition collar;
the native original torus endpoint supplies actual S/diskChartedC3(g,psi)
transversality through the existing generic kernel-transport theorem. -/
theorem selectedTwoCapUnitNativeTarget_holds : selectedTwoCapUnitNativeTarget := by
  intro T hT w
  let := lChartedSpace (ieFamily T (T.children 1 w).1)
  let := lIsManifold (ieFamily T (T.children 1 w).1)
  dsimp only
  intro g hg ψ hi hTorus
  let v := (T.children 1 w).1
  let j := (T.children 1 w).2
  let c := ieMarkedChart T v hT j
  let neg := T.sign 1 v j
  let β := betaPt neg
  let u := (crossingAngles neg).1
  let y0 : OriginalExpandedDisk T w := originalDiskGluing T w (originalHit T w)
  have hR : 0<TorusNeighborhood.collarWidth/2 := by norm_num [TorusNeighborhood.collarWidth]
  have hsrc : NativeImmersedCap.annulus (TorusNeighborhood.collarWidth/2)⊆c.source :=
    incoming_marked_chart_annulus T hT v j
  have hf : Continuous (fun y : OriginalExpandedDisk T w=>g (y:ℂ)) :=
    hg.comp continuous_subtype_val
  obtain ⟨σ,hσ,hledger⟩ := actual_selected_two_cap_noncap_ledger
    (ieSet T v) c (TorusNeighborhood.collarWidth/2) hR hsrc u β
      (OriginalExpandedDisk T w) (fun y : OriginalExpandedDisk T w=>g (y:ℂ)) y0 hf hi
  unfold selectedUnitNativeProperty
  dsimp only
  refine ⟨σ,hσ,?_⟩
  intro ε δ a b hε hεR hεσ hsmall hδ hδπ hP hleft hright dl du hdl hdu hrl hru hcl hcu
  obtain ⟨hs,hrank,hmid⟩ := selected_sphere_geometry c (TorusNeighborhood.collarWidth/2)
    ε δ a b hR hε hεR hsmall hsrc β hδ hδπ hP dl du hdl hdu hrl hru hcl hcu
  obtain ⟨p,hpa,hpn,hpg,hinc⟩ := hledger ε δ a b hε hεR hεσ hδ hδπ hP hleft hright dl du
  refine ⟨hs,hrank,hmid,p,hpa,hpn,hpg,hinc,?_⟩
  have hhit : twoCapCompressionMap c dl du ε β (phaseClock δ b) (radialProfile a b) p=
      c ((u:ℂ),-(β:ℂ)) := hpg.trans hi.1
  exact native_opposing_transverse_from_central 𝓘(ℝ,E2) c
    (twoCapCompressionMap c dl du ε β (phaseClock δ b) (radialProfile a b))
    (diskChartedC3 T w (fun y : OriginalExpandedDisk T w=>g (y:ℂ)) ψ)
    nativeCrossing hR hsrc u β (phaseClock δ b) hmid p hpa
    (hs.mdifferentiableAt (by simp)) (hrank p) hhit hTorus

/-- Extract the SAME actual endpoint chart once from the given complete
original witness. The real beta identity converts only the old torus name;
F, g, psi, native crossing, endpoint germs and the entire witness are retained. -/
theorem originalTwoCapUnitNativeFromWitnessTarget_holds : originalTwoCapUnitNativeFromWitnessTarget := by
  intro T hT w
  let := lChartedSpace (ieFamily T (T.children 1 w).1)
  let := lIsManifold (ieFamily T (T.children 1 w).1)
  dsimp only
  intro F g hWitness
  refine ⟨hWitness,?_⟩
  have hshape := hWitness
  rcases hshape with ⟨_hF,_hFvalues,_hFimage,_hg,_hgRank,_hgInt,hgcont,hrest⟩
  obtain ⟨_r,_hr,_hrsub,_hgerm,_C,_hC,_hCsub,_hfar,_H,_hends,_hfix,_hout,
    _htorus,_hincH,hinc,ψ,hψsrc,hψcross,hψform,hpos,hgerm,hmd,hNative⟩ := hrest
  have hincβ := hinc
  have hNativeβ := hNative
  rw [←ActualImmersedOpposingCapPreparation.betaPt_eq_neg_crossing] at hincβ hNativeβ
  refine ⟨ψ,hψsrc,hψcross,hψform,hpos,hgerm,hmd,hNativeβ,hincβ,?_⟩
  exact selectedTwoCapUnitNativeTarget_holds T hT w g hgcont ψ hincβ hNativeβ

end Poincare4D.ActualOriginalTwoCapUnitNative
#print axioms Poincare4D.ActualOriginalTwoCapUnitNative.selectedTwoCapUnitNativeTarget_holds
#print axioms Poincare4D.ActualOriginalTwoCapUnitNative.originalTwoCapUnitNativeFromWitnessTarget_holds
